"""Export and benchmark the optional CPU policy. No test-set or network access."""

from __future__ import annotations

import argparse
import gc
import gzip
import hashlib
import json
from pathlib import Path
import statistics
import sys
import time
import tracemalloc

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.policy import features, rows
from src.quantized import encode, load, load_packed

SOURCE = ROOT / "models/policy.json"
TARGET = ROOT / "models/policy.int8.gz"


def _original():
    return json.loads(SOURCE.read_text(encoding="utf-8"))


def _examples():
    train = ROOT / "data/train"
    bench = ROOT / "data/benchmarks"
    yield "seed", [(x["statement"], x["label"]) for x in rows(train / "seed.jsonl")]
    for subset, feedback in (("portable_valid", "feedback_valid"), ("real_valid", "feedback_real")):
        labels = {x["id"]: x["label"] for x in rows(train / (feedback + ".jsonl"))}
        yield subset, [(x["statement"], labels.get(x["id"])) for x in rows(bench / (subset + ".jsonl"))]


def _rank(model, statement):
    # Isolate just the linear ranker. No proof search, secondary rules or session setup.
    labels = model["labels"]
    scores = [0.0] * len(labels)
    for k, value in features(statement).items():
        for j, weight in enumerate(model["weights"].get(k, ())):
            scores[j] += value * weight
    return [labels[j] for j in sorted(range(len(labels)), key=lambda j: -scores[j])]


def _measure_load(fn, repeats, texts):
    times = []
    fn()
    for _ in range(repeats):
        gc.collect()
        t = time.perf_counter_ns()
        value = fn()
        times.append((time.perf_counter_ns() - t) / 1e6)
        del value
    gc.collect()
    tracemalloc.start()
    try:
        value = fn()
        gc.collect()
        retained, peak = tracemalloc.get_traced_memory()
        for s in texts:
            _rank(value, s)
        gc.collect()
        after_rank, _ = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()
    return dict(
        load_ms=round(statistics.median(times), 3),
        retained_bytes=retained,
        peak_load_bytes=peak,
        after_rank_bytes=after_rank,
    )


def _compare(examples, original, decoded, packed, cached):
    result = dict(n=len(examples), labeled=0, top1_equal=0, top3_set_equal=0, float_hits=0, int8_hits=0)
    for statement, label in examples:
        a = _rank(original, statement)
        b = _rank(decoded, statement)
        if b != _rank(packed, statement) or b != _rank(cached, statement):
            raise ValueError("Packed and decoded ranking differ")
        result["top1_equal"] += a[0] == b[0]
        result["top3_set_equal"] += set(a[:3]) == set(b[:3])
        if label is not None:
            result["labeled"] += 1
            result["float_hits"] += a[0] == label
            result["int8_hits"] += b[0] == label
    return result


def experiment(repeats):
    original, decoded, packed = _original(), load(TARGET), load_packed(TARGET)
    cached = load_packed(TARGET, cache_rows=128)
    if original.keys() != decoded.keys() or original["weights"].keys() != decoded["weights"].keys():
        raise ValueError("Policy keys changed")
    for key in original.keys() - {"weights"}:
        if original[key] != decoded[key]:
            raise ValueError(f"Unexpected metadata change at {key}")
    errors = []
    for name, row in original["weights"].items():
        error = [abs(a - b) for a, b in zip(row, decoded["weights"][name], strict=True)]
        bound = max(map(abs, row)) * (0.5 / 127 + 1e-7)
        if max(error) > bound:
            raise ValueError(f"Int8 error outside expected bound at {name}")
        errors.extend(error)
    groups = dict(_examples())
    report = dict(
        source_sha256=hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        int8_sha256=hashlib.sha256(TARGET.read_bytes()).hexdigest(),
        json_bytes=SOURCE.stat().st_size,
        gzip_json_bytes=len(gzip.compress(SOURCE.read_bytes(), compresslevel=9, mtime=0)),
        gzip_int8_bytes=TARGET.stat().st_size,
        coefficients=len(errors),
        mean_abs_error=statistics.mean(errors),
        max_abs_error=max(errors),
        agreement={k: _compare(v, original, decoded, packed, cached) for k, v in groups.items()},
        repeats=repeats,
        timings={},
    )
    loaders = {"json": _original, "decoded": lambda: load(TARGET), "packed": lambda: load_packed(TARGET)}
    loaders["cached"] = lambda: load_packed(TARGET, cache_rows=128)
    models = dict(json=original, decoded=decoded, packed=packed, cached=cached)
    samples = {k: [] for k in models}
    texts = [s for group in groups.values() for s, _ in group]
    for k, fn in loaders.items():
        report["timings"][k] = _measure_load(fn, repeats, texts)
    keys = list(models)
    for i in range(repeats):
        for k in keys:
            t = time.perf_counter_ns()
            for s in texts:
                _rank(models[k], s)
            samples[k].append((time.perf_counter_ns() - t) / len(texts) / 1e3)
        keys = keys[1:] + keys[:1]
    for k, values in samples.items():
        report["timings"][k]["us_per_rank"] = round(statistics.median(values), 3)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare the artifact without rewriting it")
    parser.add_argument(
        "--repeats", type=int, default=12, help="Repeated load/ranking measurement count"
    )
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    artifact = encode(_original())
    if args.check:
        # Ignore gzip encoder differences across Python/zlib versions.
        if gzip.decompress(artifact) != gzip.decompress(TARGET.read_bytes()):
            raise SystemExit("Quantized weights differ from current source")
    else:
        TARGET.write_bytes(artifact)
    print(json.dumps(experiment(args.repeats), indent=2))


if __name__ == "__main__":
    main()

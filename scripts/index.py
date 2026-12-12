"""Precompute the optional local lemma index and compare against the original builder."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
import sys
from time import perf_counter
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.policy import Policy, INDEX, ROOT, rows


def encode(model):
    model._build_index()
    data = json.dumps(
        [model.index, model.idf, model.norms], ensure_ascii=False, separators=(",", ":")
    ).encode()
    if len(data) > 2**20:
        raise ValueError("Index exceeds local loader limit")
    payload = zlib.compress(data, 9)
    return model.index_key() + sha256(payload).digest() + payload


def check():
    times = [[], []]
    for i in range(6):
        plain, loaded = Policy(), Policy()
        for j in [i % 2, 1 - i % 2]:
            start = perf_counter()
            if j:
                loaded._prepare()
            else:
                plain._build_index()
            times[j].append(round((perf_counter() - start) * 1000, 3))
    tests = list(rows(ROOT / "data/benchmarks/portable_valid.jsonl")) + list(
        rows(ROOT / "data/train/seed.jsonl")
    )
    for item in tests:
        s = item["statement"]
        if plain.retrieve(s) != loaded.retrieve(s):
            raise ValueError("Retrieval changed")
    print(
        json.dumps(
            dict(
                queries=len(tests),
                build_ms=times[0],
                load_ms=times[1],
                medians=list(map(median, times)),
                bytes=INDEX.stat().st_size,
            )
        )
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = encode(Policy())
    if args.check:
        raw = INDEX.read_bytes()
        if (
            raw[:32] != data[:32]
            or raw[32:64] != sha256(raw[64:]).digest()
            or zlib.decompress(raw[64:]) != zlib.decompress(data[64:])
        ):
            raise ValueError("Changed index or model")
    else:
        INDEX.write_bytes(data)
    check()

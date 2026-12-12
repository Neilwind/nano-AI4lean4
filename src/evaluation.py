"""Fixed evaluation protocol. Startup and timeout recovery are separately timed."""

from collections import Counter
import hashlib
import json
import math
import statistics
import time

from .engine import Prover
from .policy import rows
from .runtime import ROOT, VERSION
from .scheduling import PROFILE

DATASETS = (
    "portable_valid",
    "portable_test",
    "real_valid",
    "real_test",
    "fresh_portable",
    "fresh_real",
    "challenge_std",
    "challenge_real",
    "extended_real",
    "remainder_real",
)


def uses_mathlib(dataset):
    return dataset.startswith("real_") or dataset.endswith("_real")


def summary(records):
    passed = [r for r in records if r["passed"]]
    times = sorted(r["elapsed_ms"] for r in records)
    return dict(
        total=len(records),
        solved=len(passed),
        accuracy=round(len(passed) / len(records), 4),
        first_try=sum(r["attempts"] == 1 for r in passed),
        statuses=dict(Counter(r["status"] for r in records)),
        median_ms=round(statistics.median(times), 3),
        p95_ms=times[math.ceil(0.95 * len(times)) - 1],
        mean_ms=round(statistics.mean(times), 3),
        mean_attempts=round(statistics.mean(r["attempts"] for r in records), 2),
    )


def benchmark(
    dataset, model, timeout=2.0, attempts=18, baseline=False, out=None, feedback=False, progress=True
):
    if not math.isfinite(timeout) or not 0 < timeout <= 3600 or not 1 <= attempts <= 128:
        raise ValueError("无效的时限或候选数量")
    if feedback and (
        dataset not in ("portable_valid", "real_valid") or baseline or model.name != "base.json"
    ):
        raise ValueError("仅允许用 --base 和验证集生成排序反馈。")
    if dataset not in DATASETS:
        raise ValueError("未知评测分区。")
    source = ROOT / f"data/benchmarks/{dataset}.jsonl"
    start = time.perf_counter()
    prover = Prover(
        mathlib=uses_mathlib(dataset),
        model=model,
        baseline=baseline,
        legacy=feedback,
        max_attempts=attempts,
    )
    records = []
    setup = 0
    try:
        prover.start()
        startup = (time.perf_counter() - start) * 1000
        for row in rows(source):
            t = time.perf_counter()
            prover.start()
            setup += (time.perf_counter() - t) * 1000
            result = prover.prove(row["statement"], timeout)
            records.append(dict(id=row["id"], **result))
            if progress:
                print(
                    f"{row['id']:<32} {result['status']:<8} "
                    f"{result['elapsed_ms']:8.1f} ms  {result['attempts']:2} {result['label']}",
                    flush=True,
                )
    finally:
        prover.close()
    meta = dict(
        dataset=dataset,
        dataset_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
        search="legacy" if feedback else "v5",
        schedule_sha256=hashlib.sha256(PROFILE.read_bytes()).hexdigest() if PROFILE.exists() else "",
        lean=VERSION,
        model=model.name,
        model_sha256=hashlib.sha256(model.read_bytes()).hexdigest(),
        order="fixed" if baseline else "learned",
        timeout_s=timeout,
        max_attempts=attempts,
        startup_ms=round(startup, 3),
        restart_ms=round(setup, 3),
        wall_s=round(time.perf_counter() - start, 3),
    )
    report = dict(config=meta, summary=summary(records), records=records)
    if out:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(report, ensure_ascii=False, indent=2), encoding="utf-8")
    if feedback:
        filename = "feedback_real.jsonl" if dataset == "real_valid" else "feedback_valid.jsonl"
        with (ROOT / "data/train" / filename).open("w", encoding="utf-8", newline="\n") as f:
            for r in records:
                if r["passed"]:
                    print(
                        json.dumps(
                            dict(id=r["id"], label=r["label"], tactic=r["tactic"]), ensure_ascii=False
                        ),
                        file=f,
                    )
    return report

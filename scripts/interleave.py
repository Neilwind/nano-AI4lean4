"""Matched, alternating measurements in a shared, prewarmed Lean environment.

No proof result cache. Each new declaration is separated from its other run by
different declarations or a checked barrier, preventing reuse of failure snapshots.
"""

from pathlib import Path
import sys
import json
import hashlib
import time
import argparse

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.engine import Prover
from src.evaluation import summary, DATASETS, uses_mathlib
from src.policy import ROOT, rows


def run(dataset):
    real = uses_mathlib(dataset)
    path = ROOT / f"data/benchmarks/{dataset}.jsonl"
    data = list(rows(path))
    deadline = 4 if real else 2
    old, new = Prover(mathlib=real, edition=2), Prover(mathlib=real)
    old.policy._prepare = old.policy._build_index
    checker = new.checker
    old.checker = checker
    records = [[], []]
    start = time.perf_counter()
    try:
        checker.start()
        startup = round(1000 * (time.perf_counter() - start), 3)
        for i, row in enumerate(data):
            for j in (i % 2, 1 - i % 2):
                checker.start()
                if j != i % 2 and not records[1 - j][-1]["passed"]:
                    reset = checker.check(
                        "interleave_reset",
                        "theorem interleave_reset : True := by trivial",
                        time.perf_counter() + 3,
                    )
                    if not reset["ok"]:
                        raise RuntimeError("failed barrier")
                result = (old, new)[j].prove(row["statement"], deadline)
                records[j].append(
                    dict(
                        id=row["id"],
                        status=result["status"],
                        passed=result["passed"],
                        attempts=result["attempts"],
                        elapsed_ms=result["elapsed_ms"],
                        label=result["label"],
                    )
                )
    finally:
        checker.close()
    return dict(
        dataset=dataset,
        dataset_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
        startup_ms=startup,
        timeout_s=deadline,
        max_attempts=18,
        v2=summary(records[0]),
        v5=summary(records[1]),
        records=dict(v2=records[0], v5=records[1]),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dataset", choices=DATASETS)
    args = parser.parse_args()
    r = run(args.dataset)
    folder = ROOT / "outputs"
    folder.mkdir(exist_ok=True)
    (folder / f"{args.dataset}_paired.json").write_text(json.dumps(r, indent=2), encoding="utf8")
    print(r["v2"], r["v5"], flush=True)

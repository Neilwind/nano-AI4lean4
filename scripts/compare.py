"""Offline paired comparisons of CPU runs. Never mix fresh and regression scores."""

from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import statistics
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.evaluation import summary
from src.policy import rows

SETS = {
    "fresh": ("fresh_portable", "fresh_real"),
    "regression": ("portable_test", "real_test"),
    "challenge": ("challenge_std", "challenge_real"),
    "valid": ("portable_valid", "real_valid"),
    "extended": ("extended_real",),
    "remainder": ("remainder_real",),
}


def read(folder, dataset, suffix):
    source = ROOT / "data" / "benchmarks" / (dataset + ".jsonl")
    path = (folder / (dataset + suffix + ".json")).resolve()
    if not path.is_relative_to(ROOT):
        raise ValueError("Reports must be within the project")
    report = json.loads(path.read_text(encoding="utf-8"))
    config, records = report["config"], report["records"]
    if (
        config["dataset"] != dataset
        or config["dataset_sha256"] != hashlib.sha256(source.read_bytes()).hexdigest()
        or [x["id"] for x in records] != [x["id"] for x in rows(source)]
        or report["summary"] != summary(records)
    ):
        raise ValueError(f"Dataset, order or statistics mismatch in {path}")
    for row in records:
        if row["passed"] != (row["status"] == "proved") or (
            row["passed"] and row["elapsed_ms"] > 1000 * config["timeout_s"]
        ):
            raise ValueError(f"Invalid score for {row['id']}")
    return config, records


def compare(folder, group, reference):
    runs = [[], []]
    seconds = [0.0, 0.0]
    for dataset in SETS[group]:
        pair = [read(folder, dataset, suffix) for suffix in ("_" + reference, "")]
        for key in ("lean", "max_attempts", "timeout_s", "model_sha256"):
            if pair[0][0][key] != pair[1][0][key]:
                raise ValueError(f"Incompatible {key} for {dataset}")
        for i, (config, records) in enumerate(pair):
            runs[i].extend(records)
            seconds[i] += config["wall_s"]
    scores = [{r["id"] for r in side if r["passed"]} for side in runs]
    result = {"gained": sorted(scores[1] - scores[0]), "lost": sorted(scores[0] - scores[1])}
    for i, key in enumerate((reference, "default")):
        result[key] = dict(
            **summary(runs[i]),
            attempts=sum(r["attempts"] for r in runs[i]),
            wall_s=round(seconds[i], 3),
        )
    delta = [a["elapsed_ms"] - b["elapsed_ms"] for a, b in zip(*runs, strict=True)]
    result["mean_reduction_pct"] = round(100 * sum(delta) / sum(r["elapsed_ms"] for r in runs[0]), 2)
    result["median_paired_saving_ms"] = round(statistics.median(delta), 3)
    result["faster"] = sum(ms > 0 for ms in delta)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dir", type=Path, default=Path("reports/v5"))
    parser.add_argument("--group", choices=tuple(SETS) + ("all",), default="all")
    parser.add_argument("--reference", choices=("before", "fixed"), default="before")
    args = parser.parse_args()
    groups = [args.group]
    if args.group == "all":
        groups = [
            key
            for key, names in SETS.items()
            if all(
                (ROOT / args.dir / (name + suffix + ".json")).is_file()
                for name in names
                for suffix in ("", "_" + args.reference)
            )
        ]
        if not groups:
            parser.error("No complete report pairs found")
    print(
        json.dumps(
            {group: compare(ROOT / args.dir, group, args.reference) for group in groups}, indent=2
        )
    )

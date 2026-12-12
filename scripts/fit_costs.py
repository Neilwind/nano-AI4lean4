"""Fit a small per-family tactic portfolio using Lean measurements only."""

import json
import sys
from collections import defaultdict
from pathlib import Path
from statistics import mean

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.policy import ROOT, rows
from src.scheduling import family, PROFILE
from scripts.profile_tactics import examples


def fit(domain):
    corpus = {r["id"]: r["statement"] for r in examples(domain)}
    groups = defaultdict(lambda: defaultdict(list))
    for r in rows(ROOT / f"models/{domain}_costs.jsonl"):
        # Unknown IDs, including test data, are never admitted.
        bucket = family(corpus.pop(r["id"]), domain == "real")
        for name, outcome in r["outcomes"].items():
            groups[bucket][name].append(outcome)
    if corpus:
        raise ValueError("Incomplete measurement file")
    return {
        bucket: {
            name: [sum(ok for ok, _ in v), len(v), round(mean(ms for _, ms in v), 3)]
            for name, v in attempts.items()
        }
        for bucket, attempts in groups.items()
    }


if __name__ == "__main__":
    data = {k: fit(k) for k in ("portable", "real")}
    PROFILE.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    print("Profiles", {d: len(v) for d, v in data.items()})

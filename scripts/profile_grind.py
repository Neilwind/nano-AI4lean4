"""Measure lean grind configurations in rotated order using just the real validation set."""

from pathlib import Path
import json
from time import perf_counter
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.runtime import ROOT
from src.engine import Prover, parse_statement
from src.policy import rows


def run():
    options = ["grind", "grind only", "grind -ematch", "grind (splits := 0)"]
    p = Prover(mathlib=True)
    reports = []
    try:
        p.start()
        for i, row in enumerate(rows(ROOT / "data/benchmarks/real_valid.jsonl")):
            name, s = parse_statement(row["statement"], True)
            data = {}
            k = i % len(options)
            for tactic in options[k:] + options[:k]:
                t = perf_counter()
                result = p.checker.check(name, s + " := by\n  " + tactic + "\n", t + 5)
                data[tactic] = [result["ok"], round((perf_counter() - t) * 1000, 3)]
            print(name, data, flush=True)
            reports.append(dict(id=name, trials=data))
    finally:
        p.close()
    return reports


if __name__ == "__main__":
    report = run()
    (ROOT / "outputs").mkdir(exist_ok=True)
    (ROOT / "outputs/grind_probe.json").write_text(json.dumps(report, indent=2), encoding="utf8")

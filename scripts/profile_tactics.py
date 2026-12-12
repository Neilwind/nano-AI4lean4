"""Measure real Lean success and cost on validation data, never on test statements."""

from __future__ import annotations
import argparse
import sys
import json
from pathlib import Path
from textwrap import indent
from time import perf_counter

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.engine import Prover, parse_statement
from src.policy import rows, decompose
from src.runtime import ROOT


def examples(domain):
    for row in rows(ROOT / f"data/benchmarks/{domain}_valid.jsonl"):
        yield row
    if domain == "portable":
        # Distinct templates, balanced across computational and symbolic objectives.
        seen = set()
        from src.policy import fingerprint

        for r in rows(ROOT / "data/train/seed.jsonl"):
            f = tuple(sorted(fingerprint(r["statement"]).items()))
            if f not in seen:
                seen.add(f)
                yield r


def measure(domain):
    real = domain == "real"
    p = Prover(mathlib=real)
    dest = ROOT / f"models/{domain}_costs.jsonl"
    try:
        p.start()
        with dest.open("w", encoding="utf-8", newline="\n") as out:
            for row in examples(domain):
                name, s = parse_statement(row["statement"], real)
                ctx, goal = decompose(s)
                trials = {
                    "grind": "grind",
                    "omega": "omega",
                    "simp": "simp_all" if ctx else "simp",
                    "rfl": "rfl",
                    "ac_rfl": "ac_rfl",
                }
                if not ctx:
                    trials.update(decide="decide")
                if real:
                    trials = {
                        "grind": "grind",
                        "linarith": "linarith",
                        "nlinarith": "nlinarith",
                        "ring": "ring",
                        "norm_num": "norm_num",
                        "field_simp": "field_simp at * <;> nlinarith",
                    }
                    if "∧" in goal:
                        trials["linarith"] = "constructor <;> linarith"
                        trials["nlinarith"] = "constructor <;> nlinarith"
                results = {}
                for label, tac in trials.items():
                    started = perf_counter()
                    try:
                        answer = p.checker.check(
                            name, s + " := by\n" + indent(tac, "  ") + "\n", started + 6
                        )
                    except TimeoutError:
                        p.close()
                        p.start()
                        results[label] = [False, 6000]
                        continue
                    results[label] = [answer["ok"], round((perf_counter() - started) * 1000, 2)]
                print(
                    json.dumps(dict(id=row["id"], outcomes=results), ensure_ascii=False),
                    file=out,
                    flush=True,
                )
                print(name, {k: v for k, (ok, v) in results.items() if ok}, flush=True)
    finally:
        p.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("domain", choices=["portable", "real"])
    measure(parser.parse_args().domain)

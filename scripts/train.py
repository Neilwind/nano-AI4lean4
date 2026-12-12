"""Fit a sparse softmax policy offline. Only stdlib is needed, including training."""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import random
import re
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.policy import LABELS, MODEL, features, rows
from src.runtime import ROOT

TRAIN = ROOT / "data/train"
GROUPS = {
    "simp": ("simp", "simp_all", "simpa", "dsimp", "norm_cast"),
    "rewrite": ("rw", "rwa", "erw", "nth_rw", "conv", "rewrite"),
    "apply": ("exact", "apply", "refine", "exact_mod_cast"),
    "split": ("constructor", "cases", "rcases", "by_cases", "split", "rintro"),
    "assumption": ("assumption", "trivial", "contradiction"),
    "witness": ("use", "exists"), "induction": ("induction", "fun_induction"),
    "ring": ("ring", "ring_nf"), "omega": ("omega",), "grind": ("grind",),
    "linarith": ("linarith",), "nlinarith": ("nlinarith",), "rfl": ("rfl",),
    "decide": ("decide",), "ac_rfl": ("ac_rfl",), "norm_num": ("norm_num",),
    "positivity": ("positivity",), "field_simp": ("field_simp",),
}
MAP = {name: group for group, names in GROUPS.items() for name in names}


def classify(proof):
    proof = re.sub(r"^by\s+", "", proof.strip())
    if re.match(r"(?:exact|refine)\s+⟨", proof):
        return "witness"
    match = re.match(r"\w+", proof)
    return MAP.get(match[0]) if match else None


def train(epochs, tune, output):
    rng = random.Random(2026)
    samples, library = [], []
    counts, frequency = Counter(), Counter()
    digests = {}

    def add(stmt, label, weight, source):
        if label not in LABELS:
            return
        x = features(stmt)
        samples.append((x, LABELS.index(label), weight))
        frequency.update(x.keys())
        counts[source] += 1

    def read(path):
        digests[path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
        return rows(path)

    for r in read(TRAIN / "lean_train.jsonl"):
        add(r["statement"], classify(r["proof"]), 0.45, "Lean")
        if re.fullmatch(r"(Nat|Int|Rat)\.[\w.']+", r["id"]):
            library.append((r["id"], r["statement"]))
    for r in read(TRAIN / "dojo_train.jsonl"):
        add(r["state"], classify(r["first"]), 0.28, "LeanDojo")
    for r in read(TRAIN / "seed.jsonl"):
        add(r["statement"], r["label"], 2.0, "seed")

    if tune:
        for subset, filename in (("portable", "feedback_valid.jsonl"), ("real", "feedback_real.jsonl")):
            valid = {r["id"]: r["statement"] for r in rows(ROOT / f"data/benchmarks/{subset}_valid.jsonl")}
            seen = set()
            for r in read(TRAIN / filename):
                if r["id"] not in valid or r["id"] in seen:
                    raise ValueError("Expected unique validation IDs")
                seen.add(r["id"])
                add(valid[r["id"]], r["label"], 3.0, subset + "_valid")

    # Avoid learning weights for singleton library symbols. Online normalized SGD.
    weights = {k: [0.] * len(LABELS) for k, n in frequency.items() if n >= 3}
    data = [([(weights[k], v) for k, v in x.items() if k in weights], y, a)
            for x, y, a in samples]
    for epoch in range(epochs):
        rng.shuffle(data)
        for x, y, importance in data:
            z = [0.] * len(LABELS)
            for row, v in x:
                for j, w in enumerate(row):
                    z[j] += w * v
            m = max(z)
            p = [math.exp(s - m) for s in z]
            total = sum(p)
            step = (0.52 * importance / (1 + epoch * 0.24)
                    / math.sqrt(1 + sum(v*v for _, v in x)))
            grad = [step * ((j == y) - t / total) for j, t in enumerate(p)]
            for row, v in x:
                for j, g in enumerate(grad):
                    row[j] += v * g
        for row in weights.values():
            for j in range(len(row)):
                row[j] *= .988

    meta = dict(samples=counts, features=len(weights), epochs=epochs, seed=2026,
                training_sha256=digests, library_size=len(library))
    model = dict(meta=meta, labels=LABELS, library=library,
                 weights={k: [round(w, 6) for w in row] for k, row in weights.items()})
    output.parent.mkdir(exist_ok=True, parents=True)
    output.write_text(json.dumps(model, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    print(json.dumps(meta, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--epochs", type=int, default=9)
    parser.add_argument("--base", action="store_true", help="exclude validation feedback")
    args = parser.parse_args()
    if args.epochs < 1:
        parser.error("epochs must be positive")
    train(args.epochs, not args.base, MODEL.with_name("base.json") if args.base else MODEL)

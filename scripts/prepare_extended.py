"""Freeze a disjoint, typechecked miniF2F challenge without using the proving pipeline."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.engine import parse_statement
from src.runtime import TMP, local_env, toolchain

DATA = ROOT / "data" / "benchmarks"
TRAIN = ROOT / "data" / "train"
INPUT = DATA / "minif2f_test.jsonl"
OUTPUT = DATA / "extended_real.jsonl"
REMAINDER = DATA / "remainder_real.jsonl"
EXTENDED_SHA256 = "2e81234395d4059ad2a1e0476d2c7894b316d2a7e5b5196963bd0be672601081"
PREFIXES = ("algebra_", "numbertheory_", "mathd_algebra_", "mathd_numbertheory_")
LIMIT = 36
ALIASES = str.maketrans({"ℕ": "Nat", "ℤ": "Int", "ℝ": "Real", "ℚ": "Rat"})


def rows(path):
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            yield json.loads(line)


def key(s):
    body = re.sub(r"^\s*(?:theorem|lemma)\s+[\w'.]+", "", s)
    return "".join(body.translate(ALIASES).split())


def exclusions():
    names = (
        "minif2f_valid",
        "real_valid",
        "portable_valid",
        "real_test",
        "portable_test",
        "fresh_real",
        "fresh_portable",
        "challenge_std",
        "challenge_real",
    )
    files = [DATA / f"{name}.jsonl" for name in names]
    files.extend(
        TRAIN / f"{name}.jsonl"
        for name in ("lean_train", "seed", "dojo_train", "feedback_valid", "feedback_real")
    )
    ids, texts = set(), set()
    for path in files:
        for entry in rows(path):
            ids.add(entry["id"])
            if text := entry.get("statement") or entry.get("state"):
                texts.add(key(text))
    return ids, texts


def as_prop(s):
    # Keep the complete preamble, including local hypotheses. No proof term is supplied.
    name, normalized = parse_statement(s, mathlib=True)
    tail = normalized.removeprefix(f"theorem {name} ")
    depth = 0
    for pos, char in enumerate(tail):
        if char in "([{⟨":
            depth += 1
        elif char in ")]}⟩":
            depth -= 1
        elif char == ":" and depth == 0:
            return f"def {name} {tail[:pos]} : Prop := {tail[pos + 1 :]}"
    raise ValueError("Missing top-level colon")


def typecheck(items, cfg, filename):
    folder = TMP / "extended"
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / filename
    lines = [f"import {module}" for module in cfg["modules"]]
    lines.extend(["set_option autoImplicit false", "set_option linter.unusedVariables false"])
    owners = {}
    for item in items:
        lines.append(as_prop(item["statement"]))
        owners[len(lines)] = item["id"]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    lean = toolchain()
    env = local_env(lean, [ROOT / sub for sub in cfg["paths"]])
    run = subprocess.run(
        [lean, "-j2", "--json", path], cwd=ROOT, env=env, capture_output=True, timeout=240
    )
    rejected = set()
    for line in run.stdout.decode("utf-8").splitlines():
        message = json.loads(line)
        if message.get("severity") == "error":
            rejected.add(owners[message["pos"]["line"]])
    if run.returncode not in (0, 1) or bool(run.returncode) != bool(rejected):
        raise RuntimeError(f"Lean failed unexpectedly: {run.stderr[:300]!r}")
    return rejected


def encode(items):
    return b"".join(
        (json.dumps(item, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")
        for item in items
    )


def generate(cfg, remainder=False):
    ids, texts = exclusions()
    batch = []
    for item in rows(INPUT):
        if item["split"] != "test" or not item["id"].startswith(PREFIXES):
            continue
        if item["id"] in ids or key(item["statement"]) in texts:
            continue
        try:
            name, _ = parse_statement(item["statement"], mathlib=True)
            as_prop(item["statement"])
        except ValueError:
            continue
        if name != item["id"]:
            raise ValueError("Source ID does not match theorem name")
        ids.add(name)
        texts.add(key(item["statement"]))
        batch.append(dict(item, imports=cfg["modules"], opens=[]))
    batch.sort(key=lambda item: hashlib.sha256(item["id"].encode()).digest())
    prefix = "remainder_" if remainder else ""
    rejected = typecheck(batch, cfg, prefix + "pool.lean")
    passing = [item for item in batch if item["id"] not in rejected]
    selected = passing[:LIMIT]
    if remainder:
        previous = OUTPUT.read_bytes()
        if hashlib.sha256(previous).hexdigest() != EXTENDED_SHA256 or previous != encode(selected):
            raise ValueError("The original 36-problem prefix has changed")
        selected = passing[LIMIT:]
        if len(selected) != 27:
            raise ValueError("The typechecked pool size has changed")
    print(
        f"Eligible: {len(batch)}, typechecked: {len(batch) - len(rejected)}, frozen: {len(selected)}",
        flush=True,
    )
    if not selected or typecheck(selected, cfg, prefix + "frozen.lean"):
        raise RuntimeError("Selected batch did not typecheck independently")
    return encode(selected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check", action="store_true", help="Compare against frozen bytes without replacement"
    )
    parser.add_argument(
        "--remainder", action="store_true", help="Use every eligible item after the frozen prefix"
    )
    args = parser.parse_args()
    config = json.loads((ROOT / "vendor/mathlib.json").read_text(encoding="utf-8"))
    data = generate(config, remainder=args.remainder)
    output = REMAINDER if args.remainder else OUTPUT
    if args.check:
        if data != output.read_bytes():
            raise ValueError("The regenerated partition differs from the snapshot")
    else:
        output.write_bytes(data)
    print(f"Source SHA-256: {hashlib.sha256(INPUT.read_bytes()).hexdigest()}")
    print(f"Output SHA-256: {hashlib.sha256(data).hexdigest()}")

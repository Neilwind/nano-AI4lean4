"""Rebuild and type-check the elementary real algebra slices of miniF2F offline."""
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
from src.runtime import local_env, toolchain

DATA = ROOT / "data/benchmarks"
SOURCE_SHA256 = {
    "valid": "8ae8ec61cb3305398a376b45d36e5163d5021ba63599c07ebceb88785e5e3339",
    "test": "ce70128a429751858c35b75d28962ca7a252f2fce32ef3f885e888f43bc2e456",
}

# Only single-letter locals, numeric literals, arithmetic, order, conjunction,
# and fully qualified Real.sqrt. No bare functions resolved by an open namespace.
ELEMENTARY = re.compile(r"(?:Real\.sqrt|[a-z](?![a-z])|[0-9₀-₉ℝ():+*/^=≠<>≥≤∧\s-])+")


def selected(row: dict) -> bool:
    if not re.fullmatch(r"mathd_algebra_[0-9]+", row["id"]):
        return False
    body = row["statement"].removeprefix("theorem " + row["id"])
    return ("ℝ" in body and ELEMENTARY.fullmatch(body) is not None
            and not re.search(r"\^(?!\s*[0-9])", body))


def subset(split: str, modules: list[str]) -> list[dict]:
    raw = (DATA / f"minif2f_{split}.jsonl").read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA256[split]:
        raise ValueError(f"Unexpected miniF2F {split} snapshot. Run prepare_minif2f.py --check.")
    rows = [json.loads(line) for line in raw.splitlines()]
    chosen = [dict(row, imports=modules, opens=[]) for row in rows if selected(row)]
    if not chosen or any(row["split"] != split for row in chosen):
        raise ValueError(f"Missing or incorrect split: {split}")
    print(f"{split}: selected {len(chosen)} of {len(rows)} declarations")
    return chosen


def as_definition(statement: str) -> str:
    """Keep the original binders and check the conclusion against Prop."""
    declaration = statement.removeprefix("theorem ")
    depth = 0
    for i, char in enumerate(declaration):
        if char == ":" and depth == 0:
            return f"def {declaration[:i]} : Prop := {declaration[i + 1:].strip()}"
        depth += (char == "(") - (char == ")")
    raise ValueError(f"Missing target in {statement}")


def typecheck(rows: list[dict], config: dict) -> None:
    lean = toolchain()
    env = local_env(lean, [ROOT / path for path in config["paths"]])
    source = [f"import {module}" for module in config["modules"]]
    source.extend(["set_option autoImplicit false", "set_option linter.unusedVariables false"])
    source.extend(as_definition(row["statement"]) for row in rows)
    subprocess.run([lean, "--stdin"], cwd=ROOT, env=env,
                   input=("\n".join(source) + "\n").encode("utf-8"), check=True, timeout=120)
    print(f"Lean type-checked all {len(rows)} propositions. No proof search was run.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check files without replacing them")
    args = parser.parse_args()
    config = json.loads((ROOT / "vendor/mathlib.json").read_text(encoding="utf-8"))
    modules = config["modules"]
    if not modules or len(set(modules)) != len(modules):
        raise ValueError("Missing or duplicate modules in vendor/mathlib.json")
    parts = {split: subset(split, modules) for split in SOURCE_SHA256}
    rows = parts["valid"] + parts["test"]
    if len({row["id"] for row in rows}) != len(rows):
        raise ValueError("Duplicate theorem ID")
    typecheck(rows, config)
    for split, part in parts.items():
        path = DATA / f"real_{split}.jsonl"
        encoded = "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in part).encode("utf-8")
        if args.check:
            if path.read_bytes() != encoded:
                raise ValueError(f"File differs from reproducible subset: {path.name}")
        else:
            path.write_bytes(encoded)


if __name__ == "__main__":
    main()

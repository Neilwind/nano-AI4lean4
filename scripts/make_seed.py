"""Build and kernel-check a deterministic, self-contained Lean 4 training set."""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "data" / "train" / "seed.jsonl"
LEAN_HOME = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0"
SEED = 436004


def generate() -> list[dict[str, str]]:
    rng = random.Random(SEED)
    records = []
    seen = set()

    def add(label: str, signature: str, tactic: str | None = None) -> None:
        # De-duplicate before alpha renaming. Assign opaque IDs after shuffling.
        if signature in seen:
            raise ValueError(f"Duplicate: {signature}")
        seen.add(signature)
        var = dict(zip("xyz", rng.sample(list("abcmnpqrstuvwxyz"), 3)))

        def rename(s: str) -> str:
            return re.sub(r"\b[xyz]\b", lambda m: var[m[0]], s)

        records.append((rename(signature), "by " + rename(tactic or label), label))

    # Closed arithmetic. Each family has six different instances.
    for a, b in zip(rng.sample(range(7, 48), 6), rng.sample(range(3, 13), 6)):
        k = rng.randrange(2, 6)
        add("decide", f": ({a} : Nat) + {b} * {k} = {a + b*k}")
        add("decide", f": ({a} : Nat) ^ {k} % {b} = {pow(a, k, b)}")
        add("decide", f": ({a} : Nat) / {b} = {a // b}")
        add("decide", f": ({b} : Nat) ∣ {a*b}")
        add("decide", f": ¬ ({b} : Nat) ∣ {a*b + 1}")
        add("decide", f": Nat.gcd {a*k} {b*k} = {math.gcd(a*k, b*k)}")
        add("decide", f": Nat.lcm {a} {b} = {math.lcm(a, b)}")
        add("decide", f": Nat.Coprime {a} {a+1}")
        add("decide", f": ({a} : Nat) ^ 2 < {a*a + b}")
        add("decide", f": ({a} : Nat) - {a+b} = 0")
        add("decide", f": (-{a} : Int) * {b} + {k} = {-a*b + k}")
        add("decide", f": (-{a} : Int) % {b} = {(-a) % b}")
        add("decide", f": ({b} : Int) ∣ {-a*b}")
        add("decide", f": ({a} : Int) - {a+b} = -{b}")
        add("decide", f": (-{a} : Int) ^ {k} = {(-a)**k}")
        add("decide", f": ({a} : Nat) % {b} < {b} ∧ {a} / {b} ≤ {a}")

    # Linear constraints, positive and negative numbers, division and congruence.
    for k in rng.sample(range(3, 25), 6):
        a, b = rng.sample(range(1, k), 2)
        add("omega", f"(x : Nat) : (x + {k}) - {a} = x + {k-a}")
        add("omega", f"(x : Nat) : ({k} * x + {a}) / {k} = x")
        add("omega", f"(x : Int) : ({k} * x - {a}) % {k} = {k-a}")
        add("omega", f"(x : Nat) : x % {k} = 0 ↔ {k} ∣ x")
        add("omega", f"(x : Int) : {k} ∣ x * {k} + {k*b}")
        add("omega", f"(x : Nat) : (x + {a}) % {k} ≤ {k-1}")
        add("omega", f"(x : Int) : (x / {k}) * {k} + x % {k} = x")
        add("omega", f"(x : Nat) (h : {k} * x = {k*a}) : x = {a}")
        add("omega", f"(x : Int) (h : x + {a} ≤ {k}) : x ≤ {k-a}")
        add("omega", f"(x y : Nat) (h : x + y < {k}) : y < {k}")
        add("omega", f"(x y : Int) (h : x + {k} ≤ y) : x + {a} < y")
        add("omega", f"(x y : Nat) (h : x ≤ y) : {k} * x + {a} ≤ {k} * y + {k}")
        add("omega", f"(x y : Int) (h : x + y = {k}) (g : x - y = {k-2*a}) : y = {a}")
        add("omega", f"(x y z : Nat) (h : x + {a} ≤ y) (g : y + {k} ≤ z) : x + {k+a} ≤ z")
        add("omega", f"(x : Int) : {k} * x + {a} ≤ {k*b+a} → x ≤ {b}")
        add("omega", f"(x y : Nat) (h : x = y + {k}) : x - y = {k}")

    # Polynomial normalization and substitution of nonlinear hypotheses.
    for k in rng.sample(range(2, 16), 6):
        add("grind", f"(x : Nat) : (x + {k})^2 = x^2 + {2*k} * x + {k*k}")
        add("grind", f"(x : Int) : (x - {k})^2 = x^2 - {2*k} * x + {k*k}")
        add("grind", f"(x : Int) : (x - {k}) * (x + {k}) = x^2 - {k*k}")
        add("grind", f"(x : Nat) : (x + {k})^3 = x^3 + {3*k} * x^2 + {3*k*k} * x + {k**3}")
        add("grind", f"(x y : Nat) : x * (y + {k}) = x * y + {k} * x")
        add("grind", f"(x y : Int) : (x - y) * {k} = {k} * x - y * {k}")
        add("grind", f"(x y : Nat) : (x + {k} * y)^2 = x^2 + {2*k} * x * y + {k*k} * y^2")
        add("grind", f"(x y : Int) : (x - {k} * y) * (x + {k} * y) = x^2 - {k*k} * y^2")
        add("grind", f"(x y : Nat) : ({k} * x)^2 * y = {k*k} * y * x * x")
        add("grind", f"(x y : Int) : (x + y)^2 - (x - y)^2 + {k} = 4 * x * y + {k}")
        add("grind", f"(x y : Nat) (h : x * y = {k}) : x * (y + 1) = x + {k}")
        add("grind", f"(x y : Int) (h : x = y + {k}) : x^2 - y^2 = {k} * (x + y)")
        add("grind", f"(x y z : Nat) : (x + y) * (z + {k}) = x * z + y * z + {k} * (x + y)")
        add("grind", f"(x y z : Int) : x * (y - z) + {k} * z = x * y + ({k} - x) * z")
        add("grind", f"(x y : Nat) : x^2 * y + {k} * x * y = x * (x + {k}) * y")

    for k in rng.sample(range(3, 12), 3):
        add("rfl", f"(x : Nat) : (x + {k}).succ = x + {k+1}")
        add("rfl", f"(x : Nat) : (x + {k}).pred = x + {k-1}")
        add("rfl", f"(x : Nat) : x * {k} = x * {k-1} + x")
        add("rfl", f"(x : Nat) : x ^ {k} = x ^ {k-1} * x")
        add("rfl", f"(x : Int) : x - {k} = x + -{k}")
        add("rfl", f"(x : Nat) : {k} ^ (x + 1) = {k} ^ x * {k}")

        add("simp", f"(x : Nat) : Nat.gcd (x + {k}) (x + {k}) = x + {k}")
        add("simp", f"(x : Nat) : Nat.lcm (x * {k}) (x * {k}) = x * {k}")
        add("simp", f"(x : Nat) : (x * {k}) % {k} = 0")
        add("simp", f"(x : Nat) : (x + {k}) - {k} = x")
        add("simp", f"(x : Int) : -(-({k} * x)) = {k} * x")
        add("simp", f"(x : Int) : (x + {k}) ^ 0 = 1")
        add("simp", f"(x : Int) : x * {k} + 0 = x * {k}")
        add("simp", f"(x : Nat) : Nat.gcd (x ^ {k}) 0 = x ^ {k}")

        add("ac_rfl", f"(x y : Nat) : (x + {k}) + y = y + x + {k}")
        add("ac_rfl", f"(x y : Int) : x * (y * {k}) = {k} * x * y")
        add("ac_rfl", f"(x y : Nat) : x * {k} * y = y * ({k} * x)")
        add("ac_rfl", f"(x y : Int) : x + y + {k} + x = x + {k} + x + y")
        add("ac_rfl", f"(x y z : Nat) : x + ({k} + (y + z)) = z + x + (y + {k})")
        add("ac_rfl", f"(x y z : Int) : x * y * (z * {k}) = (y * {k}) * (x * z)")
        add("ac_rfl", f"(x y : Nat) : x^2 + {k} + y^2 = y^2 + ({k} + x^2)")
        add("ac_rfl", f"(x y : Int) : (x + {k}) * (y - {k}) = (y - {k}) * (x + {k})")

        add("rewrite", f"(x y : Nat) : Nat.gcd (x + {k}) y = Nat.gcd y (x + {k})", "rw [Nat.gcd_comm]")
        add("rewrite", f"(x y : Nat) : Nat.lcm x (y * {k}) = Nat.lcm (y * {k}) x", "rw [Nat.lcm_comm]")
        add("rewrite", f"(x y : Nat) : Nat.gcd (x + {k}) y * Nat.lcm (x + {k}) y = (x + {k}) * y", "rw [Nat.gcd_mul_lcm]")
        add("rewrite", f"(x y : Nat) : (x + y * {k}) % {k} = x % {k}", "rw [Nat.add_mul_mod_self_right]")
        add("rewrite", f"(x y : Nat) : x ^ (y + {k}) = x ^ y * x ^ {k}", "rw [Nat.pow_add]")
        add("rewrite", f"(x y : Int) : x * (y - {k}) = x * y - x * {k}", "rw [Int.mul_sub]")
        add("rewrite", f"(x y : Nat) (h : x = y + {k}) : x^2 = (y + {k})^2", "rw [h]")
        add("rewrite", f"(x : Int) : (x % {k}) % {k} = x % {k}", "rw [Int.emod_emod]")

        add("apply", f"(x y : Nat) : Nat.gcd (x + {k}) y ∣ x + {k}", "apply Nat.gcd_dvd_left")
        add("apply", f"(x y : Nat) : Nat.gcd x (y * {k}) ∣ y * {k}", "apply Nat.gcd_dvd_right")
        add("apply", f"(x y : Nat) : x ∣ Nat.lcm x (y + {k})", "apply Nat.dvd_lcm_left")
        add("apply", f"(x y : Nat) : y + {k} ∣ Nat.lcm x (y + {k})", "apply Nat.dvd_lcm_right")
        add("apply", f"(x y : Nat) (h : x ∣ y) : x ∣ y + x * {k}", "apply Nat.dvd_add h; apply Nat.dvd_mul_right")
        add("apply", f"(x y : Int) (h : x ∣ y) (g : y ∣ {k}) : x ∣ {k}", "apply Int.dvd_trans h g")
        add("apply", f"(x : Nat) (h : x ∣ {k}) : x ≤ {k}", "apply Nat.le_of_dvd (by decide) h")
        add("apply", f"(x : Nat) (h : 0 < x) : 0 < x ^ {k}", "apply Nat.pow_pos h")
        add("apply", f"(x y : Nat) (h : x < y) : {k} ^ x < {k} ^ y", "apply Nat.pow_lt_pow_right (by decide) h")
        add("apply", f"(x y : Int) (h : x ≤ y) : {k} * x ≤ {k} * y", "apply Int.mul_le_mul_of_nonneg_left h; decide")

        add("witness", f"(x : Nat) : ∃ y : Nat, y = x + {k}", f"exact ⟨x + {k}, rfl⟩")
        add("witness", f"(x : Int) : ∃ y : Int, y + {k} = x", f"exact ⟨x - {k}, by omega⟩")
        add("witness", f"(x : Nat) : ∃ y : Nat, y > x + {k}", f"exact ⟨x + {k+1}, by omega⟩")
        add("witness", f"(x : Nat) : ∃ y : Nat, x = {k} * y + x % {k}", f"exact ⟨x / {k}, by omega⟩")
        add("witness", f"(x : Int) : ∃ y : Int, y^2 = x^2 + {2*k} * x + {k*k}", f"exact ⟨x + {k}, by grind⟩")
        add("witness", f"(x : Nat) : ∃ y : Nat, y + x = 2 * x + {k}", f"exact ⟨x + {k}, by omega⟩")
        add("witness", f"(x y : Nat) (h : x + {k} = y) : ∃ z : Nat, y = x + z", f"exact ⟨{k}, h.symm⟩")
        add("witness", f"(x : Nat) : {k} ∣ x * {k} + {k*k}", f"exact ⟨x + {k}, by omega⟩")
        add("witness", f"(x y : Int) : x ∣ y * x + {k} * x", f"exact ⟨y + {k}, by grind⟩")
        add("witness", f"(x : Nat) : x ∣ (x + {k}) * x", f"exact ⟨x + {k}, by ac_rfl⟩")

        def induction(goal: str, step: str = "rw [Nat.pow_succ]; omega") -> None:
            add("induction", f"(x : Nat) : {goal}",
                "induction x with\n  | zero => decide\n  | succ x ih => " + step)

        induction(f"x < {k} ^ x")
        induction(f"x * {k-1} + 1 ≤ {k} ^ x")
        induction(f"{k} ^ x % {k-1} = 1")
        induction(f"{k-1} ∣ {k} ^ x - 1",
                  f"rw [Nat.pow_succ]; have hp : 0 < {k} ^ x := Nat.pow_pos (by decide); omega")
        induction(f"{k} ^ x ≤ {k+1} ^ x", "rw [Nat.pow_succ, Nat.pow_succ]; omega")
        induction(f"x + {k-1} ≤ {k} ^ (x + 1)", f"rw [Nat.pow_succ {k} (x + 1)]; omega")

        add("split", f"(x y : Nat) (h : x + y ≤ {k}) : x ≤ {k} ∧ y ≤ {k}", "constructor <;> omega")
        add("split", f"(x : Int) (h : x = {k}) : 0 < x ∧ x ≤ {k}", "constructor <;> omega")
        add("split", f"(x : Nat) : x + {k} ≤ {k} ↔ x = 0", "constructor <;> omega")
        add("split", f"(x : Int) : x - {k} = 0 ↔ x = {k}", "constructor <;> omega")
        add("split", f"(x : Nat) : x < {k} ∨ {k} ≤ x", f"by_cases h : x < {k}; exact .inl h; exact .inr (by omega)")
        add("split", f"(x : Int) : x ≤ {k} ∨ x ≥ {k+1}", f"by_cases h : x ≤ {k}; exact .inl h; exact .inr (by omega)")
        add("split", f"(x : Int) : (if x ≤ 0 then -x else x) + {k} ≥ {k}", "split <;> omega")
        add("split", f"(x : Nat) : (if x ≤ {k} then {k} - x else 0) = {k} - x", "split <;> omega")

        for binders, prop in [
            ("(x : Nat)", f"x < {k}"),
            ("(x y : Int)", f"x + {k} = y"),
            ("(x : Nat)", f"{k} ∣ x"),
            ("(x : Int)", f"x % {k} = 1"),
            ("(x y : Nat)", f"Nat.gcd x y = {k}"),
            ("(x y : Nat)", f"x ^ {k} ≤ y"),
        ]:
            add("assumption", f"{binders} (h : {prop}) : {prop}")

    rng.shuffle(records)
    return [dict(id=f"seed{i:04d}", statement=f"theorem seed{i:04d} {stmt}",
                 proof=proof, label=label)
            for i, (stmt, proof, label) in enumerate(records, 1)]


def verify(rows: list[dict[str, str]], home: Path) -> None:
    lean = home / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    tmp = ROOT / ".tmp"
    tmp.mkdir(exist_ok=True)
    env = dict(os.environ, TEMP=str(tmp), TMP=str(tmp), TMPDIR=str(tmp), LEAN_SYSROOT=str(home))
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)
    commands = ["import Std", "set_option autoImplicit false", "set_option maxHeartbeats 180000"]
    for row in rows:
        commands.append(f"{row['statement']} := {row['proof']}")
        commands.append(f"#print axioms {row['id']}")
    result = subprocess.run(
        [str(lean), "-j4", "--stdin"], env=env, cwd=ROOT, timeout=240,
        input=("\n".join(commands) + "\n").encode(), stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    output = result.stdout.decode(errors="replace")
    reports = {}
    diagnostics = []
    for line in output.splitlines():
        match = re.fullmatch(r"'(seed\d+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        if match:
            reports[match[1]] = set(match[2].split(", ")) if match[2] else set()
        elif line.strip():
            diagnostics.append(line)
    if result.returncode or diagnostics:
        raise SystemExit("\n".join(diagnostics) or f"Lean exited {result.returncode}.")
    for row in rows:
        if row["id"] not in reports or reports[row["id"]] - {"propext", "Quot.sound", "Classical.choice"}:
            raise SystemExit(f"Axiom audit failed for {row['id']}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-home", type=Path, default=LEAN_HOME)
    parser.add_argument("--check", action="store_true", help="Compare without rewriting the corpus.")
    args = parser.parse_args()
    rows = generate()
    verify(rows, args.lean_home.resolve())
    content = "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows).encode()
    if args.check:
        if OUTPUT.read_bytes() != content:
            raise SystemExit("seed.jsonl differs from the verified data.")
    else:
        OUTPUT.parent.mkdir(parents=True, exist_ok=True)
        OUTPUT.write_bytes(content)
    print(f"Verified {len(rows)} theorems, SHA-256 {hashlib.sha256(content).hexdigest()}")
    print(dict(sorted(Counter(row["label"] for row in rows).items())))


if __name__ == "__main__":
    main()

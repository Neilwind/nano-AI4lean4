"""Mathlib certificates for modular obstructions, witnesses and integer equations."""

from __future__ import annotations

from math import isqrt
import re
from textwrap import indent

from .arithmetic import ID, bindings
from .nt_v3 import _residues

_NUM = r"[0-9]{1,8}"


def _obstruction(hyps, goal):
    atom = rf"(?:({_NUM})\s*\*\s*)?({ID})\s*\^\s*([2-9])"
    match = re.fullmatch(rf"{atom}\s*([+-])\s*{atom}\s*≠\s*(-?{_NUM})", goal)
    if not match:
        return None
    a, x, d, op, b, y, e, value = match.groups()
    typ = hyps.get(x)
    if typ not in ("Int", "Nat") or typ != hyps.get(y) or (typ == "Nat" and op == "-"):
        return None
    powers = [(int(a or 1), x, int(d)), (int(b or 1) * (1 if op == "+" else -1), y, int(e))]
    for m in range(2, 14):
        reachable = {0}
        lines = []
        for coeff, var, k in powers:
            if coeff % m == 0:
                continue
            residues = sorted({pow(i, k, m) for i in range(m)})
            reachable = {(r + coeff * v) % m for r in reachable for v in residues}
            lines.append((var, k, residues))
        if int(value) % m in reachable or any(len(r) > 6 for _, _, r in lines):
            continue
        proof = []
        for j, (var, k, residues) in enumerate(lines):
            target = " ∨ ".join(f"{var}^{k}%{m}={r}" for r in residues)
            step = _residues({var: typ}, target)
            if not step:
                return None
            proof.append(f"have hmod{j} : {target} := by\n" + indent(step, "  "))
        return "\n".join([*proof, "omega"])
    return None


def _counterexample(goal):
    """Search coordinate witnesses to refute a proposed characterization of divisibility."""
    head = re.fullmatch(rf"¬\s*\(\s*∀\s+({ID})\s+({ID})\s*:\s*(?:Int|Nat)\s*,\s*(.+)\s*↔\s*(.+)\)", goal)
    if not head:
        return None
    a, b, left, right = head.groups()
    pair = re.fullmatch(
        rf"\(\s*∃\s+({ID})\s+({ID})\s*,\s*{a}\s*=\s*({_NUM})\s*\*\s*\1\s*∧\s*{b}\s*=\s*({_NUM})\s*\*\s*\2\s*\)",
        left.strip(),
    )
    target = re.fullmatch(
        rf"\(\s*∃\s+({ID})\s*,\s*{a}\s*\^\s*([1-9])\s*\+\s*{b}\s*\^\s*([1-9])\s*=\s*({_NUM})\s*\*\s*\1\s*\)",
        right.strip(),
    )
    if not pair or not target or not int(target[4]):
        return None
    for i, j in ((0, 1), (1, 0)):
        x, y = i * int(pair[3]), j * int(pair[4])
        m = int(target[4])
        if (pow(x, int(target[2]), m) + pow(y, int(target[3]), m)) % m:
            return f"intro hiff\nobtain ⟨k,hk⟩ := (hiff {x} {y}).mp ⟨{i},{j},by decide⟩\nomega"
    return None


def _difference_product(hyps, goal):
    for diff in hyps.values():
        h = re.fullmatch(rf"({ID})\s*-\s*({ID})\s*=\s*({_NUM})", diff)
        if not h:
            continue
        x, y, k = h.groups()
        if not int(k) or hyps.get(x) != "Nat" or hyps.get(y) != "Nat" or not (x in goal or y in goal):
            continue
        for hyp in hyps.values():
            m = re.fullmatch(rf"(?:{x}\s*\*\s*{y}|{y}\s*\*\s*{x})\s*=\s*({_NUM})", hyp)
            if m:
                r = (isqrt(int(k) ** 2 + 4 * int(m[1])) - int(k)) // 2
                if r * (r + int(k)) == int(m[1]):
                    return f"have hsum : {x} = {y} + {k} := by omega\nhave hy : {y} = {r} := by nlinarith\nomega"
    return None


def _squares(hyps, goal):
    """Collect coefficients of sums of translated integer squares of one natural."""
    for value in hyps.values():
        eq = re.fullmatch(rf"([^=]+)\s*=\s*({_NUM})", value)
        if not eq or "Int" not in value or "^" not in value:
            continue
        cast = rf"\(\s*({ID})\s*:\s*Int\s*\)"
        terms = re.findall(cast, eq[1])
        if not terms or len(terms) > 8 or len(set(terms)) != 1:
            continue
        x = terms[0]
        if hyps.get(x) != "Nat" or x not in goal:
            continue
        expr = re.sub(r"\s+", "", re.sub(cast, "X", eq[1]))
        parts = re.findall(rf"(?:\(X([+-]{_NUM})\)|X)\^2", expr)
        if len(parts) != len(terms) or re.sub(rf"(?:\(X[+-]{_NUM}\)|X)\^2", "Z", expr) != "+".join(
            "Z" for _ in parts
        ):
            continue
        offsets = [int(v or 0) for v in parts]
        a, b, c = len(parts), sum(offsets), sum(v * v for v in offsets) - int(eq[2])
        delta = b * b - a * c
        if delta < 0 or isqrt(delta) ** 2 != delta:
            continue
        roots = {z // a for z in (-b - isqrt(delta), -b + isqrt(delta)) if z >= 0 and z % a == 0}
        if len(roots) == 1:
            r = roots.pop()
            return f"""have hi : ({x} : ℤ) = {r} := by nlinarith [Int.natCast_nonneg {x}]
have hx : {x} = {r} := by omega
rw [hx] <;> decide"""
    return None


def _prime_exponent(hyps, goal):
    m = re.fullmatch(rf"Nat\.Prime\s+({ID})", goal)
    if not m:
        return None
    n = m[1]
    for name, value in hyps.items():
        h = re.fullmatch(rf"Nat\.Prime\s*\(\s*([2-9])\s*\^\s*{n}\s*-\s*1\s*\)", value)
        if not h:
            continue
        b = h[1]
        if b != "2" and not any(re.fullmatch(rf"(?:2\s*≤\s*{n}|1\s*<\s*{n})", v) for v in hyps.values()):
            continue
        return f"""have hf := Nat.prime_def_lt'.mp {name}
apply Nat.prime_def_lt'.mpr
constructor
· by_contra hc
  have hsmall : {n} ≤ 1 := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < {b}) hsmall
  omega
· intro d hd hdn hdvd
  have ll : {b}^2 ≤ {b}^d := Nat.pow_le_pow_right (by decide) hd
  have lt : {b}^d < {b}^{n} := (Nat.pow_lt_pow_iff_right (by decide : 1 < ({b} : Nat))).mpr hdn
  exact hf.2 ({b}^d-1) (by omega) (by omega) ((Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1 < ({b}:Nat))).mpr hdvd)"""
    return None


def suggest(ctx, goal):
    if len(goal) > 340 or len(ctx) > 750:
        return
    hyps = dict(bindings(ctx))
    if "≠" in goal and "^" in goal:
        result = _obstruction(hyps, goal)
    elif goal.startswith("¬") and "↔" in goal:
        result = _counterexample(goal)
    elif goal.startswith("Nat.Prime"):
        result = _prime_exponent(hyps, goal)
    elif "Int" in ctx and "^" in ctx and "Nat" in ctx:
        result = _squares(hyps, goal)
    elif "Nat" in ctx and "-" in ctx and "*" in ctx:
        result = _difference_product(hyps, goal)
    else:
        return
    if result:
        yield result

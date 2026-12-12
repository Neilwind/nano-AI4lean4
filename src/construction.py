"""Direct certificates for linear witnesses, periodic gaps and finite natural pairs."""

from fractions import Fraction
import math
import re

from .arithmetic import ID, N, bindings
from .linear import _expression, _TOKEN


def linear_witness(hyps, v, typ, body):
    # Solve one equality for the witness exactly, then have Lean check all conditions.
    names = [v] + [x for x, t in hyps.items() if t == typ and x != v]
    if not 2 <= len(names) <= 6:
        return
    env = {x: [Fraction(j == i) for j in range(len(names) + 1)] for i, x in enumerate(names)}
    for part in body.split("∧"):
        if part.count("=") != 1:
            continue
        try:
            left, right = (_expression(_TOKEN.findall(e), env) for e in part.split("="))
        except (ValueError, IndexError, ZeroDivisionError):
            continue
        row = [a - b for a, b in zip(left, right)]
        if not row[0]:
            continue
        coeff = [-q / row[0] for q in row[1:]]
        den = math.lcm(*(q.denominator for q in coeff))
        if (typ != "Real" and den != 1) or den > 10000:
            continue
        chunks = []
        for x, q in zip(names[1:] + [""], coeff):
            if not q:
                continue
            k = int(abs(q) * den)
            atom = (x if k == 1 else f"{k} * {x}") if x else str(k)
            sign = ("-" if not chunks else " - ") if q < 0 else (" + " if chunks else "")
            chunks.append(sign + atom)
        expr = "".join(chunks) or "0"
        if den > 1:
            expr = f"({expr}) / {den}"
        goals = ", ?_" * (body.count("∧") + 1)
        finish = "linarith" if typ == "Real" else "omega"
        yield f"refine ⟨{expr}{goals}⟩\nall_goals {finish}"
        return


def next_residue(hyps, v, body):
    # First number strictly above x in an admissible class modulo the LCM.
    start = re.search(rf"\b({ID})\s*<\s*{v}\b", body)
    conditions = re.findall(rf"\b{v}\s*%\s*{N}\s*=\s*{N}", body)
    if not start or not 1 <= len(conditions) <= 5:
        return
    x = start[1]
    if hyps.get(x) != "Nat":
        return
    cond = [(int(m), int(r)) for m, r in conditions]
    period = math.lcm(*(m for m, _ in cond))
    if not 1 <= period <= 4096:
        return
    r = next((j for j in range(period) if all(j % m == a for m, a in cond)), None)
    if r is not None:
        yield f"refine ⟨{period} * (({x} + {period - r}) / {period}) + {r}, ?_⟩\nomega"


def positive(hyps, x):
    return any(
        re.fullmatch(rf"(?:0\s*<\s*{x}|{x}\s*>\s*0|1\s*≤\s*{x}|{x}\s*≥\s*1)", h) for h in hyps.values()
    )


def dio(hyps, goal):
    for name, h in hyps.items():
        m = re.fullmatch(rf"{N}\s*\*\s*({ID})\s*\+\s*{N}\s*\*\s*({ID})\s*=\s*{N}", h)
        if not m:
            continue
        u, a, v, b, n = m.groups()
        u, v, n = map(int, (u, v, n))
        if a == b or not u or not v or n // u > 1600:
            continue
        if any(hyps.get(x) != "Nat" for x in (a, b)):
            continue
        pairs = [
            (i, (n - u * i) // v)
            for i in range(int(positive(hyps, a)), n // u + 1)
            if (n - u * i) % v == 0 and (n - u * i) // v >= int(positive(hyps, b))
        ]
        if len(pairs) == 1 and any(ch in goal for ch in "*/^%"):
            x, y = pairs[0]
            yield f"""have hsol : {a} = {x} ∧ {b} = {y} := by omega
rw [hsol.1, hsol.2] <;> decide"""


def symmetric(hyps, goal):
    # On a symmetric sum it suffices to bound the smaller of two positive factors.
    for name, h in hyps.items():
        m = re.fullmatch(rf"({ID})\s*\*\s*({ID})\s*=\s*{N}", h)
        if not m:
            continue
        a, b, p = m.groups()
        p = int(p)
        if a == b or not 1 <= p <= 10000 or not all(hyps.get(x) == "Nat" for x in (a, b)):
            continue
        terms = goal.split("∨")
        if not 2 <= len(terms) <= 10 or not all(
            re.fullmatch(rf"\s*{a}\s*\+\s*{b}\s*=\s*{N}\s*", t) for t in terms
        ):
            continue
        limit = math.isqrt(p) + 1
        table = re.sub(rf"\b{a}\s*\+\s*{b}\b", f"i + {p} / i", goal)
        projected = re.sub(rf"\b{a}\s*\+\s*{b}\b", "x + y", goal)
        yield f"""have checkPair : ∀ x y : Nat, x * y = {p} → x ≤ y → ({projected}) := by
  intro x y hp hle
  have hsq : x*x ≤ {p} := hp ▸ Nat.mul_le_mul_left x hle
  have hb : x < {limit} := by
    apply Nat.lt_of_not_le
    intro hbad
    have := Nat.mul_le_mul hbad hbad
    omega
  have hx : x ≠ 0 := by intro hz; rw [hz, Nat.zero_mul] at hp; contradiction
  have ht : ∀ i : Nat, i < {limit} → i ∣ {p} → ({table}) := by decide
  have hv := ht x hb (hp ▸ Nat.dvd_mul_right x y)
  rw [← hp, Nat.mul_div_cancel_left _ (by omega)] at hv
  exact hv
rcases Nat.le_total {a} {b} with hle | hle
· exact checkPair {a} {b} {name} hle
· rw [Nat.add_comm {a} {b}]
  exact checkPair {b} {a} (by rw [Nat.mul_comm, {name}]) hle"""


def suggest(ctx, goal):
    if not ctx or len(ctx) + len(goal) > 900:
        return
    hyps = dict(bindings(ctx))
    ex = re.fullmatch(rf"∃\s+({ID})\s*:\s*(Nat|Int|Real)\s*,\s*(.+)", goal)
    if ex and len(goal) < 300:
        v, typ, body = ex.groups()
        if typ == "Nat" and "%" in body:
            yield from next_residue(hyps, v, body)
        yield from linear_witness(hyps, v, typ, body)
    if "*" in ctx and "Nat" in ctx:
        yield from dio(hyps, goal)
        if "∨" in goal:
            yield from symmetric(hyps, goal)
        for h in hyps.values():
            sq = re.fullmatch(rf"({ID})\s*\*\s*\1\s*([<≤])\s*{N}", h)
            if sq and hyps.get(sq[1]) == "Nat" and re.fullmatch(rf"{sq[1]}\s*[≤<]\s*{N}", goal):
                limit = math.isqrt(max(0, int(sq[3]) - (sq[2] == "<"))) + 1
                yield f"""have hb : {sq[1]} < {limit} := by
  apply Nat.lt_of_not_le
  intro hlarge
  have := Nat.mul_le_mul hlarge hlarge
  omega
omega"""

"""Small finite sums and sets, cast transfer and interpolation for polynomial identities."""

import math
import re

from .arithmetic import bindings, ID, N
from .real_v3 import _parse


def interval_set(hyps, goal):
    match = re.fullmatch(rf"({ID})\.card\s*=\s*{N}", goal)
    if not match or hyps.get(match[1]) != "Finset Int":
        return
    s = match[1]
    for h, t in hyps.items():
        m = re.fullmatch(
            rf"∀\s*\(?\s*({ID})\s*:\s*Int\s*\)?\s*,\s*\1\s*∈\s*{s}\s*↔\s*abs\s*\(\s*\1\s*([-+])\s*{N}\s*\)\s*≤\s*.+",
            t,
        )
        if not m:
            continue
        center = int(m[3]) * (1 if m[2] == "-" else -1)
        n = int(match[2])
        if not 1 <= n <= 27 or n % 2 == 0:
            continue
        # The claim gives the expected width. Prove both membership directions in Lean.
        elements = ", ".join(str(j) for j in range(center - n // 2, center + n // 2 + 1))
        yield f"""have hset : {s} = {{{elements}}} := by
  ext i
  rw [{h}]
  simp [abs_le]
  omega
rw [hset]
decide"""


def integral_factors(hyps):
    for h, t in hyps.items():
        m = re.fullmatch(rf"∀\s+({ID})\s*:\s*Real\s*,\s*([^=]{{1,90}})\s*=\s*(.+)", t)
        if not m:
            continue
        x, expression, factors = m.groups()
        factor = rf"\(\s*({ID})\s*\*\s*{x}\s*([+-])\s*([0-9]{{1,4}})\s*\)"
        pair = re.fullmatch(factor + r"\s*\*\s*" + factor, factors)
        if not pair:
            continue
        a, sc, c, b, sd, d = pair.groups()
        if a == b or any(hyps.get(v) != "Int" for v in (a, b)):
            continue
        c, d = int(sc + c), int(sd + d)
        try:
            poly = _parse(expression, [x])
        except (ValueError, SyntaxError, IndexError, RecursionError):
            continue
        if not c or not d or poly.get((), 0) != c * d:
            continue
        lead, linear = poly.get((x, x), 0), poly.get((x,), 0)
        if any(u.denominator != 1 or abs(u) > 10**7 for u in (lead, linear)):
            continue
        lead, linear = int(lead), int(linear)
        # Substitute d*a = linear-c*b into a*b = lead and factor over the integers.
        disc = linear**2 - 4 * c * d * lead
        if disc < 0 or math.isqrt(disc) ** 2 != disc:
            continue
        roots = [
            w // (2 * c)
            for w in (linear + math.isqrt(disc), linear - math.isqrt(disc))
            if w % (2 * c) == 0
        ]
        if not roots:
            continue
        r = roots[0]
        yield f"""have hplus := {h} 1
have hminus := {h} (-1)
have hprod : ({a} : Real) * {b} = {lead} := by linarith only [hplus, hminus]
have hlin : {d} * ({a} : Real) + ({c})*{b} = {linear} := by linarith only [hplus, hminus]
norm_cast at hprod hlin
have hroots : ({b} - ({r})) * (({c}) * {b} + ({c * r - linear})) = 0 := by grind
rcases mul_eq_zero.mp hroots with hx | hx <;> omega"""


def suggest(ctx, goal):
    if len(ctx) + len(goal) > 1200:
        return
    s = ctx + " " + goal
    if "Finset.range" in s:
        limits = re.findall(r"Finset\.range\s+(\d{1,4})\b", s)
        if len(limits) == s.count("Finset.range") and sum(map(int, limits)) <= 32:
            rule = "Finset.prod_range_succ" if "∏" in s else "Finset.sum_range_succ"
            yield f"norm_num [{rule}] at * <;> first | omega | linarith | grind"
    if not ctx:
        return
    hyps = dict(bindings(ctx))
    if ".card" in goal:
        yield from interval_set(hyps, goal)
    if "∀" in ctx and "Real" in ctx and "Int" in ctx:
        yield from integral_factors(hyps)
    cast = re.fullmatch(rf"({ID})\s*=\s*(-?[0-9]{{1,9}})", goal)
    if (
        cast
        and hyps.get(cast[1]) in ("Int", "Nat")
        and "Real" in ctx
        and ("↑" in ctx or re.search(rf"\b{cast[1]}\s*:\s*Real", ctx))
    ):
        yield f"exact_mod_cast (show ({cast[1]} : Real) = {cast[2]} by linarith)"

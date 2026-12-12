"""Additional exact real certificates for sparse forms, intervals and arithmetic means."""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
import re

from .real_v3 import _BINDER, _add, _atom, _linarith, _mul, _parse, _relation, _squares


def _sqrt(goal, names):
    """Recognize a visible square root of the square of the other side."""
    left, right = (s.strip() for s in goal.split("="))
    if right.startswith("Real.sqrt"):
        left, right = right, left
    if not left.startswith("Real.sqrt"):
        return None
    radicand = left[len("Real.sqrt") :].strip()
    rhs = _parse(right, names)
    if _parse(radicand, names) != _mul(rhs, rhs):
        return None
    return f"rw [show ({radicand} : Real) = ({right}) ^ 2 by ring, Real.sqrt_sq (by linarith)]"


def _gram(q):
    """The support of the diagonal tells us how to pair distinct degree-four variables."""
    if not all(len(m) == 4 for m in q) or not any(len(set(m)) == 4 for m in q):
        return None
    basis = [m[::2] for m, v in q.items() if v > 0 and m[::2] == m[1::2]]
    if not 2 <= len(basis) <= 10:
        return None
    gram = {}
    for m, v in q.items():
        choices = [
            (a, b) for a, b in combinations_with_replacement(basis, 2) if tuple(sorted(a + b)) == m
        ]
        if not choices:
            return None
        a, b = min(choices, key=lambda pair: pair[0] != pair[1])
        gram[tuple(sorted((_atom(a), _atom(b))))] = v
    squares = _squares(gram)
    return _linarith(squares) if squares else None


def _quotient(q, p, x):
    """Long division by a known nonnegative polynomial, allowing a nonnegative constant remainder."""
    degree = max(map(len, p), default=0)
    if degree == 0 or any(z != x for m in p for z in m):
        return None
    out = {}
    for n in range(max(map(len, q)), degree - 1, -1):
        term = (x,) * n
        if term in q:
            factor = {(x,) * (n - degree): q[term] / p[(x,) * degree]}
            out.update(factor)
            q = _add(q, _mul(factor, p, 4), -1)
    if set(q) <= {()} and q.get((), 0) >= 0 and out and max(map(len, out)) <= 2:
        return _squares(out)
    return None


def _interval(q, bounds):
    variables = {v for m in q for v in m}
    if len(variables) != 1 or max(map(len, q)) < 2:
        return None
    x = next(iter(variables))
    factors = []
    for h, op, p in bounds:
        if op == "=" or set(p) - {(x,), ()} or not p.get((x,)):
            continue
        proof = h if op in ("≤", "≥") else f"(le_of_lt {h})"
        factors.append((p, f"(sub_nonneg.mpr {proof})"))
    pairs = [(_mul(a, b), f"(mul_nonneg {u} {v})") for (a, u), (b, v) in combinations(factors, 2)]
    for p, h in factors + pairs:
        squares = _quotient(q, p, x)
        if squares is not None:
            return _linarith([h, *(f"mul_nonneg {h} ({s})" for s in squares)])
    return None


def _mean(q, names, bounds):
    """Bound the product of three nonnegative terms by the cube of their mean."""
    if len(names) != 3 or not any(len(m) == 3 for m in q):
        return None
    product = tuple(sorted(names))
    coeff = [F(1)] * 3
    facts = []
    constraint = None
    if set(q) <= {product, ()} and q.get(product, 0) < 0:
        for h, op, p in bounds:
            if (op != "=" and p.get((), 0) <= 0) or any(len(m) > 1 for m in p):
                continue
            weights = [-p.get((x,), 0) / p[()] for x in names] if p.get((), 0) else []
            if not weights or min(weights) <= 0:
                continue
            if -q[product] > 27 * q.get((), 0) * weights[0] * weights[1] * weights[2]:
                continue
            coeff = weights
            constraint = (h, op)
            break
        else:
            return None
    else:
        total = {(n,): F(1) for n in names}
        amgm = _add(_mul(_mul(total, total), total, 3), {product: F(27)}, -1)
        scale = q.get((names[0],) * 3, 0)
        if scale <= 0 or _add(q, amgm, -scale):
            return None
    if any(abs(v.numerator) > 10**6 or v.denominator > 10**6 for v in coeff):
        return None
    u, v, w = [x if k == 1 else f"({k} * {x})" for x, k in zip(names, coeff)]
    m = f"(({u}+{v}+{w})/3)"
    steps = [
        f"have hLo := mul_nonneg (show 0 ≤ {w} by linarith) (sq_nonneg ({u}-{v}))",
        f"have hHi := mul_nonneg (show 0 ≤ 4*{m}-{w} by linarith) (sq_nonneg ({w}-{m}))",
    ]
    if constraint:
        h, op = constraint
        if op == "=":
            steps.append(f"have hSum : {u}+{v}+{w} = 1 := by linarith only [{h}]")
            facts.append("congrArg (fun t : Real => t ^ 3) hSum")
        else:
            total = f"({u}+{v}+{w})"
            steps.append(f"have hSum : {total} ≤ 1 := by linarith only [{h}]")
            steps.append(
                "have hCube := mul_nonneg (sub_nonneg.mpr hSum) "
                f"(show 0 ≤ {total}^2 + {total} + 1 by linarith [sq_nonneg {total}])"
            )
            facts.append("hCube")
    steps.append(_linarith(["hLo", "hHi", *facts]))
    return "\n".join(steps)


def _fraction(expr):
    """Print a small affine polynomial without changing its scale."""
    if any(abs(v.numerator) > 10**6 or v.denominator > 10**6 for v in expr.values()):
        raise ValueError("large substitution")
    return " + ".join(f"({v}) * {m[0]}" if m else f"({v})" for m, v in expr.items()) or "0"


def _reciprocal(goal, names, bounds):
    """Clear two positive affine denominators, then reduce to one variable using a linear constraint."""
    left, op, right = re.split(r"([≤≥])", goal)
    if op == "≤":
        left, right = right, left
    match = re.fullmatch(
        r"\s*(\d{1,6})\s*/\s*(\([^()]+\)|\w+)\s*\+\s*(\d{1,6})\s*/\s*(\([^()]+\)|\w+)\s*", left
    )
    if not match:
        return None
    a, b, c, d = match.groups()
    u, v = _parse(b, names), _parse(d, names)
    if any(len(m) > 1 for m in u.keys() | v.keys()):
        return None
    q = _add(_add({}, v, F(a)), u, F(c))
    lower = re.fullmatch(r"\s*(\d{1,6})\s*/\s*(\([^()]+\)|\w+)\s*", right)
    if lower:
        numerator, denominator = lower.groups()
        q = _add(_mul(q, _parse(denominator, names)), _mul(u, v), -F(numerator))
    else:
        q = _add(q, _mul(_mul(u, v), _parse(right, names)), -1)
    terms = _squares(q)
    if terms:
        return "field_simp <;> " + _linarith(terms)
    x = names[0]
    for h, sign, p in bounds:
        if sign != "=" or any(len(m) > 1 for m in p) or not p.get((x,)):
            continue
        expr = {m: -v / p[(x,)] for m, v in p.items() if m != (x,)}
        substituted = {}
        for m, t in q.items():
            row = {(): t}
            for z in m:
                row = _mul(row, expr if z == x else {(z,): F(1)})
            substituted = _add(substituted, row)
        terms = _squares(substituted)
        if terms:
            return "\n".join(
                [
                    "field_simp",
                    f"rw [show {x} = {_fraction(expr)} by linarith only [{h}]]",
                    _linarith(terms),
                ]
            )
    return None


def _propose(ctx, goal):
    names = [x for g in re.findall(r"\(([\w' ]+)\s*:\s*Real\)", ctx) for x in g.split()]
    if not 1 <= len(names) <= 6:
        return None
    if "=" in goal and "Real.sqrt" in goal:
        return _sqrt(goal, names)
    if not ("≤" in goal or "≥" in goal) or any(c in goal for c in "∀∃→↔"):
        return None
    bounds = []
    for h, expr in _BINDER.findall(ctx):
        if any(c in expr for c in "=≥≤<>"):
            try:
                bounds.append((h, *_relation(expr, names)))
            except (ValueError, SyntaxError):
                continue
    if len(bounds) > 8:
        return None
    if len(names) == 2 and goal.count("/") >= 2 and "∧" not in goal:
        result = _reciprocal(goal, names, bounds)
        if result:
            return result
    if goal.count("∧") > 1:
        return None
    steps = []
    for part in goal.split("∧"):
        _, q = _relation(part, names, 4)
        proof = _gram(q) or _interval(q, bounds) or _mean(q, names, bounds)
        if not proof:
            return None
        steps.append(proof)
    if len(steps) == 1:
        return steps[0]
    return "constructor\n" + "\n".join("· " + s.replace("\n", "\n  ") for s in steps)


def suggest(ctx: str, goal: str) -> list[str]:
    if len(ctx) + len(goal) > 1400 or len(goal) > 360 or not ("Real" in ctx or "ℝ" in ctx):
        return []
    try:
        proof = _propose(" ".join(ctx.replace("ℝ", "Real").split()), " ".join(goal.split()))
    except (ValueError, SyntaxError, ZeroDivisionError, RecursionError, IndexError):
        return []
    return [proof] if proof and len(proof) < 1600 else []

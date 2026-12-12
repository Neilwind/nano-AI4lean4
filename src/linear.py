"""Bounded exact elimination for Mathlib proof suggestions. Lean checks the proof."""
from __future__ import annotations

from fractions import Fraction
import operator
import re

_NAME = re.compile(r"[^\W\d_][\w']*")
_TOKEN = re.compile(r"[^\W\d_][\w']*|[0-9]+(?:\.[0-9]+)?|\S")
_REL = {"=": operator.eq, "≠": operator.ne, "<": operator.lt, "≤": operator.le,
        ">": operator.gt, "≥": operator.ge}
_MAX_VARS, _MAX_ROWS, _MAX_BITS = 6, 12, 64


def _small(values):
    if any(max(v.numerator.bit_length(), v.denominator.bit_length()) > _MAX_BITS
           for v in values):
        raise ValueError("coefficient too large")
    return values


def _combine(a, factor, b):
    return _small([x + factor * y for x, y in zip(a, b)])


def _expression(tokens, env):
    """Parse a small arithmetic grammar. Vectors store coefficients, then a constant."""
    width = len(next(iter(env.values())))
    pos = 0

    def accept(symbol):
        nonlocal pos
        if pos < len(tokens) and tokens[pos] == symbol:
            pos += 1
            return True
        return False

    def factor(depth):
        nonlocal pos
        if depth > 12:
            raise ValueError("too many parentheses")
        negative = accept("-")
        if accept("("):
            v = expression(depth + 1)
            if accept(":") and not (accept("ℝ") or accept("Real")):
                raise ValueError("unsupported type")
            if not accept(")"):
                raise ValueError("unbalanced parentheses")
        else:
            t = tokens[pos]
            pos += 1
            if t in env:
                v = env[t]
            elif t[0].isdigit() and len(t) <= 9:
                v = [Fraction(0)] * (width - 1) + [Fraction(t)]
            else:
                raise ValueError("unknown atom")
        if accept("^"):
            exponent = tokens[pos]
            pos += 1
            if (any(v[:-1]) or not exponent.isdecimal() or len(exponent) > 2
                    or int(exponent) > 12):
                raise ValueError("unsupported power")
            v = _small([*v[:-1], v[-1] ** int(exponent)])
        return [-q for q in v] if negative else v

    def product(depth):
        nonlocal pos
        value = factor(depth)
        while pos < len(tokens) and tokens[pos] in ("*", "/"):
            divide = tokens[pos] == "/"
            pos += 1
            rhs = factor(depth)
            if any(rhs[:-1]):
                if divide or any(value[:-1]):
                    raise ValueError("nonlinear hypothesis")
                value, rhs = rhs, value
            scalar = 1 / rhs[-1] if divide else rhs[-1]
            value = _small([q * scalar for q in value])
        return value

    def expression(depth):
        nonlocal pos
        value = product(depth)
        while pos < len(tokens) and tokens[pos] in ("+", "-"):
            sign = 1 if tokens[pos] == "+" else -1
            pos += 1
            value = _combine(value, sign, product(depth))
        return value

    result = expression(0)
    if pos != len(tokens):
        raise ValueError("unsupported syntax")
    return result


def _context(tokens):
    names, equations, bound = [], [], set()
    pos = 0
    while pos < len(tokens):
        end = {"(": ")", "{": "}"}[tokens[pos]]
        colon = tokens.index(":", pos + 1)
        ids = tokens[pos+1:colon]
        if (not ids or len(set(ids)) != len(ids)
                or any(not _NAME.fullmatch(v) or v in bound for v in ids)):
            raise ValueError("invalid binder")
        bound.update(ids)
        pos = colon + 1
        depth = 0
        while tokens[pos] != end or depth:
            depth += (tokens[pos] == "(") - (tokens[pos] == ")")
            if not 0 <= depth <= 12:
                raise ValueError("invalid nesting")
            pos += 1
        body = tokens[colon+1:pos]
        pos += 1
        if body in (["Real"], ["ℝ"]):
            names.extend(ids)
        elif body.count("=") == 1:
            equations.append(body)
    if not 0 < len(names) <= _MAX_VARS or not 0 < len(equations) <= _MAX_ROWS:
        raise ValueError("unsupported system size")
    return names, equations, bound


def _solve(names, equations):
    env = {x: [Fraction(int(j == i)) for j in range(len(names) + 1)]
           for i, x in enumerate(names)}
    rows = []
    for eq in equations:
        i = eq.index("=")
        rows.append(_combine(_expression(eq[:i], env), -1, _expression(eq[i+1:], env)))

    # Gauss-Jordan elimination. A variable is determined iff its reduced row has
    # only one nonzero coefficient, even when unrelated variables remain free.
    pivot = 0
    for col in range(len(names)):
        idx = next((i for i in range(pivot, len(rows)) if rows[i][col]), None)
        if idx is None:
            continue
        rows[pivot], rows[idx] = rows[idx], rows[pivot]
        row = rows[pivot] = _small([q / rows[pivot][col] for q in rows[pivot]])
        for i, other in enumerate(rows):
            if i != pivot and other[col]:
                rows[i] = _combine(other, -other[col], row)
        pivot += 1
    if any(row[-1] for row in rows[pivot:]):
        raise ValueError("inconsistent system")
    return {names[row.index(1)]: [-row[-1]] for row in rows[:pivot]
            if sum(bool(q) for q in row[:-1]) == 1}


def suggest(ctx: str, goal: str) -> str | None:
    """Suggest only when exact substitution proves a supported numerical relation."""
    if len(ctx) + len(goal) > 4096 or "=" not in ctx or ("Real" not in ctx and "ℝ" not in ctx):
        return None
    tokens, target = _TOKEN.findall(ctx), _TOKEN.findall(goal)
    if len(tokens) > 320 or len(target) > 96:
        return None
    try:
        names, equations, bound = _context(tokens)
        needed = [v for v in names if v in target]
        if not needed:
            return None
        i, = [i for i, t in enumerate(target) if t in _REL]
        values = _solve(names, equations)
        if not all(v in values for v in needed):
            return None
        lhs, rhs = _expression(target[:i], values), _expression(target[i+1:], values)
        if not _REL[target[i]](lhs[0], rhs[0]):
            return None
    except (ValueError, KeyError, IndexError, ZeroDivisionError):
        return None

    proofs, lemmas = [], []
    index = 0
    for v in needed:
        while f"hv{index}" in bound:
            index += 1
        h = f"hv{index}"
        index += 1
        q = values[v][0]
        literal = str(q.numerator) if q.denominator == 1 else f"{q.numerator} / {q.denominator}"
        proofs.append(f"have {h} : {v} = {literal} := by linarith")
        lemmas.append(h)
    return "\n".join([*proofs, f"norm_num [{', '.join(lemmas)}]"])

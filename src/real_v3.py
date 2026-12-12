"""Bounded rational quadratic certificates. Python suggests, Lean rechecks all identities."""

from __future__ import annotations

import ast
import itertools
import math
import re
from fractions import Fraction as F

_NAME = r"[^\W\d_][\w']*"
_BINDER = re.compile(rf"\(({_NAME})\s*:\s*(.*?)(?=\)\s*(?:$|\({_NAME}\s*:))")
# Monomials are sorted tuples of names, with () denoting the constant coefficient.
_ONE = {(): F(1)}


def _limited(v):
    # Limits degree-zero constants as well, e.g. deeply nested repeated fourth powers.
    if max(v.numerator.bit_length(), v.denominator.bit_length()) > 512:
        raise ValueError("coefficient too large")
    return v


def _add(p, q, k=1):
    out = p.copy()
    for m, v in q.items():
        out[m] = _limited(out.get(m, 0) + k * v)
        if not out[m]:
            del out[m]
    return out


def _mul(p, q, degree=2):
    out = {}
    for a, v in p.items():
        for b, w in q.items():
            if len(a) + len(b) > degree:
                raise ValueError("polynomial degree limit")
            pair = tuple(sorted(a + b))
            out[pair] = _limited(out.get(pair, 0) + v * w)
    return {m: v for m, v in out.items() if v}


def _parse(expr, names, degree=2):
    # Preserve Lean identifiers verbatim. Python's treatment of subscript digits
    # would alias distinct variable names if they were fed directly into ast.
    index = {n: f"r{i}" for i, n in enumerate(names)}
    src = re.sub(_NAME, lambda m: index.get(m[0], "!"), expr)
    if not re.fullmatch(r"[-+*/()^0-9r ]{1,220}", src) or re.search(r"\d{10}|\*\*|//", src):
        raise ValueError("unsupported expression")
    tree = ast.parse(src.strip().replace("^", "**"), mode="eval")
    if sum(1 for _ in ast.walk(tree)) > 100:
        raise ValueError("expression too long")

    def visit(node):
        if isinstance(node, ast.Name):
            return {(names[int(node.id[1:])],): F(1)}
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return {(): F(node.value)} if node.value else {}
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return _add({}, visit(node.operand), -1)
        if isinstance(node, ast.BinOp):
            a, b = visit(node.left), visit(node.right)
            if isinstance(node.op, (ast.Add, ast.Sub)):
                return _add(a, b, -1 if isinstance(node.op, ast.Sub) else 1)
            if isinstance(node.op, ast.Mult):
                return _mul(a, b, degree)
            if isinstance(node.op, ast.Div) and set(b) == {()}:
                return _add({}, a, 1 / b[()])
            if isinstance(node.op, ast.Pow) and set(b) == {()} and b[()] in range(1, degree + 1):
                out = a
                for _ in range(1, int(b[()])):
                    out = _mul(out, a, degree)
                return out
        raise ValueError("unsupported polynomial")

    return visit(tree.body)


def _relation(expr, names, degree=2):
    left, op, right = re.split(r"([=<>≤≥])", expr)
    a, b = _parse(left, names, degree), _parse(right, names, degree)
    if op in ("≥", ">"):
        a, b = b, a
    return op, _add(b, a, -1)


def _linear(p):
    """Clear denominators and common factors in a linear form used inside a square."""
    den = math.lcm(*(v.denominator for v in p.values()))
    coeff = {k: int(v * den) for k, v in p.items()}
    d = math.gcd(*coeff.values())
    out = ""
    for k in sorted(coeff, key=lambda m: (not m, m)):
        v = coeff[k] // d
        if abs(v) > 10**8:
            raise ValueError("certificate too large")
        out += (" - " if v < 0 else " + ") if out else ("-" if v < 0 else "")
        if not k:
            out += str(abs(v))
        else:
            factor = f"{abs(v)} * " if abs(v) != 1 else ""
            out += factor + (f"({k[0]})" if " " in k[0] else k[0])
    return out


def _squares(p, strict=False):
    """Complete squares one variable at a time, with exact rational pivots."""
    terms = []
    for x in sorted({v for m in p for v in m}):
        a = p.get((x, x), 0)
        if not a:
            if any(x in m for m in p):
                return None
            continue
        if a < 0:
            return None
        row = {(x,): F(1)}
        for m, v in p.items():
            if x in m and m != (x, x):
                row[tuple(y for y in m if y != x)] = v / (2 * a)
        p = _add(p, _mul(row, row), -a)
        terms.append(f"sq_nonneg ({_linear(row)})")
    if p.get((), 0) < 0 or (strict and not p.get((), 0)):
        return None
    return terms


def _linarith(terms):
    return "linarith only [" + ", ".join(dict.fromkeys(terms)) + "]"


def _atom(two):
    a, b = two
    return f"{a} ^ 2" if a == b else f"{a} * {b}"


def _lift(poly, paired):
    """Lift products to quadratic atoms. Different pairings give different Gram matrices."""
    lifted = {}
    for m, v in poly.items():
        key = m
        if len(m) == 4:
            a, b, c, d = m
            if (paired and v > 0 and a == b and c == d) or (not paired and a != b and b == c):
                key = (_atom((a, c)), _atom((b, d)))
            else:
                key = (_atom((a, b)), _atom((c, d)))
        elif len(m) == 3:
            a, b, c = m
            key = (_atom((a, b)), c) if a == b or paired else (a, _atom((b, c)))
        elif len(m) == 2 and v < 0 and paired:
            key = (_atom(m),)
        lifted[tuple(sorted(key))] = v
    return lifted


def _quartic(expr, names):
    if len(names) > 4 or ("^" not in expr and expr.count("*") < 3):
        return None
    op, q = _relation(expr, names, 4)
    if op == "=" or not any(len(m) >= 3 for m in q):
        return None
    choices = []
    for paired in [True, False]:
        lifted = _lift(q, paired)
        terms = _squares(lifted, op in ("<", ">"))
        if terms:
            choices.append(terms)
            if len(terms) == 1:
                break
        if len(names) == 2 and paired and op in ("≤", "≥"):
            # Add zero in the form x²*y² - (xy)² to explore a few nearby matrices.
            x, y = sorted(names)
            cross = tuple(sorted([_atom((x, x)), _atom((y, y))]))
            diagonal = (_atom((x, y)),) * 2
            scale = max(abs(v) for v in q.values())
            for k in (F(-1), F(1), F(-1, 2), F(1, 2), F(-2), F(2)):
                test = _add(lifted, {cross: F(1), diagonal: F(-1)}, scale * k)
                terms = _squares(test)
                if terms:
                    choices.append(terms)
                    if len(terms) == 1:
                        break
    if not choices:
        return None
    return _linarith(min(choices, key=lambda t: (len(t), sum(map(len, t)))))


def _diagonal_multiplier(q, p):
    """Minimize a positive diagonal quadratic on one affine hyperplane."""
    if any(len(m) > 1 for m in p) or any(len(m) == 2 and m[0] != m[1] for m in q):
        return None
    total = -p.get((), 0)
    weight = F(0)
    for m, v in p.items():
        if not m:
            continue
        pivot = q.get(m + m, 0)
        if pivot <= 0:
            return None
        total += v * q.get(m, 0) / (2 * pivot)
        weight += v * v / (2 * pivot)
    return total / weight if weight else None


def _bound(expr, names, hyps):
    try:
        op, q = _relation(expr, names)
    except ValueError:
        return _quartic(expr, names)
    if op == "=":
        return None
    strict = op in ("<", ">")
    direct = _squares(q, strict)
    if direct:
        return _linarith(direct)
    for h, sign, p in hyps:
        k = _diagonal_multiplier(q, p)
        if k and (k > 0 or sign == "="):
            terms = _squares(_add(q, p, -k), strict)
            if terms:
                return _linarith([h, *terms])
        # Add a multiple of a hypothesis. Pick a shared coefficient to cancel.
        for m in sorted(q.keys() & p.keys()):
            k = q[m] / p[m]
            if k < 0 and sign != "=":
                continue
            terms = _squares(_add(q, p, -k), strict)
            if terms:
                return _linarith([h, *terms])
    if max(map(len, q), default=0) != 1 or strict:
        return None
    # q = c + L. When c > 0, prove c² ≥ L², then add (c + L)².
    # When c < 0, prove L² ≥ c² and use positivity for both original sides.
    c = q.get((), 0)
    linear = {m: v for m, v in q.items() if m}
    for h, sign, p in hyps:
        if not any(len(m) == 2 for m in p):
            continue
        sq = _mul(q, q)
        # A tangency at a quadratic endpoint may already give the desired halfspace.
        for m in sq:
            if len(m) != 2 or m not in p:
                continue
            k = -p[m] / sq[m]
            if k < 0 and sign != "=":
                continue
            residual = _add(p, sq, k)
            first = next(iter(linear))
            scale = residual.get(first, 0) / q[first]
            rem = _add(residual, q, -scale)
            if scale * k > 0 and set(rem) <= {()} and rem.get((), 0) * scale <= 0:
                return _linarith([h, f"sq_nonneg ({_linear(q)})"])
        if not c or not p.get((), 0):
            continue
        target = _add({(): c * c}, _mul(linear, linear), -1)
        if c < 0:
            target = _add({}, target, -1)
        k = target[()] / p[()]
        if sign != "=" and k < 0:
            continue
        terms = _squares(_add(target, p, -k))
        if terms is None:
            continue
        if c > 0:
            return _linarith([h, *terms, f"sq_nonneg ({_linear(q)})"])
        return "apply (sq_le_sq₀ (by positivity) (by positivity)).mp\n" + _linarith([h, *terms])
    return None


def _root(v):
    if v < 0:
        return None
    a, b = math.isqrt(v.numerator), math.isqrt(v.denominator)
    if a * a == v.numerator and b * b == v.denominator:
        return F(a, b)
    return None


def _factor(p):
    variables = {v for m in p for v in m}
    if len(variables) != 1:
        return None
    x = next(iter(variables))
    a, b, c = (p.get(k, 0) for k in [(x, x), (x,), ()])
    if not a:
        return None
    d = _root(b * b - 4 * a * c)
    if d is None:
        return None
    factors = []
    for s in (-1, 1):
        row = _add({(x,): F(1)}, _ONE, (b + s * d) / (2 * a))
        factors.append(f"({_linear(row)})")
    return x, " * ".join(factors)


def _roots(goal, names, hyps):
    """Eliminate one shared term, split at rational roots, solve the linear branches."""
    _, equation = _relation(goal, names)
    if any(len(m) > 1 for m in equation):
        return None
    wanted = {v for m in equation for v in m}
    if not (1 <= len(wanted) <= 2):
        return None
    equations = [(h, p) for h, op, p in hyps if op == "="]
    order = [h for h, op, p in hyps if op != "=" and all(len(m) <= 1 for m in p)]
    if not order:
        return None
    candidates = [([h], p) for h, p in equations]
    for (a, p), (b, q) in itertools.combinations(equations, 2):
        for m in sorted(p.keys() & q.keys()):
            if m:
                candidates.append(([a, b], _add(p, q, -p[m] / q[m])))
    steps, cases, known = [], [], set()
    for assumptions, p in candidates:
        factor = _factor(p)
        if not factor:
            continue
        x, product = factor
        if x not in wanted or x in known:
            continue
        name = f"hRoots{len(known)}"
        known.add(x)
        steps.append(f"have {name} : {product} = 0 := by " + _linarith(assumptions))
        cases.append(f"rcases mul_eq_zero.mp {name} with {name}|{name}")
        order.append(name)
        if known == wanted:
            steps.append(" <;> ".join(cases + [_linarith(order)]))
            return "\n".join(steps)
    return None


def _radicals(ctx, goal):
    pair = re.search(rf"Real.sqrt +({_NAME})\s*([+-])\s*Real.sqrt +({_NAME})\b", goal)
    if not pair:
        return None
    x, op, y = pair.groups()
    if goal.count("=") != 1:
        return None
    sides = goal.split("=")
    nonneg = ["by positivity", "by positivity"]
    negate = False
    if op == "-":
        index = 0 if pair[0] in sides[0] else 1
        if sides[index].strip() != pair[0]:
            return None
        negate = sides[1 - index].strip().startswith("-")
        nonneg[index] = "by exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))"
    for h, expr in _BINDER.findall(ctx):
        m = re.fullmatch(rf"({_NAME})\s*\*\s*({_NAME})\s*=\s*(\d{{1,8}})", expr)
        if not m or set(m.group(1, 2)) != {x, y}:
            continue
        a, b, n = m.groups()
        root = _root(F(n))
        terms = re.findall(r"Real.sqrt +(\w+)", goal)
        radicands = re.findall(r"Real.sqrt\s*\(([^()]{1,80})\)", goal)
        if root is None and not radicands:
            continue
        terms.extend(f"({r})" for r in radicands)
        if len(terms) > 5:
            return None
        facts = [f"Real.sq_sqrt (by positivity : (0:Real) ≤ {v})" for v in dict.fromkeys(terms)]
        product = f"Real.sqrt {n}" if root is None else str(root)
        return "\n".join(
            [
                f"have hprod : Real.sqrt {a} * Real.sqrt {b} = {product} := by",
                f"  rw [← Real.sqrt_mul (by positivity), {h}]",
                *(["  norm_num"] if root is not None else []),
                *(["apply neg_injective", "simp only [neg_sub, neg_neg]"] if negate else []),
                f"apply (sq_eq_sq₀ ({nonneg[0]}) ({nonneg[1]})).mp",
                "linarith [" + ", ".join(facts) + "]",
            ]
        )
    return None


def _propose(ctx, goal):
    names = [x for g in re.findall(r"\(([\w' ]+)\s*:\s*Real\)", ctx) for x in g.split()]
    if not 1 <= len(names) <= 6:
        return None
    if "Real.sqrt" in goal:
        return _radicals(ctx, goal)
    if not any(c in goal for c in "≥≤<>") and not (
        "=" in goal and "^" in ctx and any(c in ctx for c in "≥≤<>")
    ):
        return None
    hyps = []
    for h, expr in _BINDER.findall(ctx):
        if not any(c in expr for c in "=≥≤<>"):
            continue
        try:
            op, relation = _relation(expr, names)
            hyps.append((h, op, relation))
            if op == "=" and "=" not in goal and max(map(len, relation), default=0) == 1:
                a, b = (_parse(side, names) for side in expr.split("="))
                if max(map(len, a.keys() | b.keys()), default=0) == 1:
                    squared = _add(_mul(b, b), _mul(a, a), -1)
                    hyps.append((f"congrArg (fun t : Real => t ^ 2) {h}", "=", squared))
        except (ValueError, SyntaxError):
            continue
    if len(hyps) > 8:
        return None
    if "=" in goal:
        return _roots(goal, names, hyps)
    prefix = ""
    # Treat reciprocal ratios as independent atoms related by their unit product.
    m = re.search(rf"\b({_NAME})\s*/\s*({_NAME})\b", goal)
    if m and all(x in names for x in m.groups()):
        x, y = m.groups()
        if x == y:
            return None
        a, b = f"{x} / {y}", f"{y} / {x}"
        for s, t, alias in ((x, y, "ratioA"), (y, x, "ratioB")):
            goal, count = re.subn(rf"\b{s}\s*/\s*{t}\b", alias, goal)
            if not count:
                return None
        names.extend(["ratioA", "ratioB"])
        prefix = f"have hRatio : ({a}) * ({b}) = 1 := by field_simp\n"
        hyps.append(("hRatio", "=", {("ratioA", "ratioB"): F(1), (): F(-1)}))
    parts = goal.split("∧")
    if len(parts) > 2:
        return None
    steps = [_bound(part, names, hyps) for part in parts]
    if not all(steps):
        return None
    proof = (
        steps[0]
        if len(steps) == 1
        else "constructor\n" + "\n".join("· " + step.replace("\n", "\n  ") for step in steps)
    )
    if prefix:
        proof = proof.replace("ratioA", f"({a})").replace("ratioB", f"({b})")
    return prefix + proof


def suggest(ctx: str, goal: str) -> list[str]:
    if len(ctx) + len(goal) > 1700 or len(goal) > 420 or not ("Real" in ctx or "ℝ" in ctx):
        return []
    try:
        proof = _propose(" ".join(ctx.replace("ℝ", "Real").split()), " ".join(goal.split()))
    except (ValueError, SyntaxError, ZeroDivisionError, RecursionError, IndexError):
        return []
    return [proof] if proof and len(proof) < 1850 else []

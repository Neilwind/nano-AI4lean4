"""Small, bounded proof certificates for real algebra. Lean validates each proposal."""

from __future__ import annotations

from fractions import Fraction
import ast
import math
import re

_NAME = r"[^\W\d_][\w']*"
_NUM = r"-?\s*\d{1,7}(?:\s*/\s*\d{1,7})?"
_FACTOR = rf"({_NAME})(?:\s*\^\s*([1-9]))?"
_MONO = rf"{_FACTOR}\s*([*/])\s*{_FACTOR}"
_EQUATION = re.compile(rf"\(({_NAME})\s*:\s*({_MONO})\s*=\s*({_NUM})\s*\)")


def _root(n, degree):
    """Exact integer root or None. Avoid rounding large powers through float."""
    if n < 0:
        v = _root(-n, degree)
        return -v if v is not None else None
    low, high = 0, 1 << ((n.bit_length() + degree - 1) // degree)
    while low <= high:
        mid = (low + high) // 2
        power = mid**degree
        if power == n:
            return mid
        if power < n:
            low = mid + 1
        else:
            high = mid - 1
    return None


def _isolate(rows, j):
    """A signed integer combination of the exponents eliminates the other variable."""
    a, b = (row[2][1 - j] for row in rows)
    d = math.gcd(a, b)
    u, v = b // d, -a // d
    degree = u * rows[0][2][j] + v * rows[1][2][j]
    if degree < 0:
        degree, u, v = -degree, -u, -v
    if degree % 2 == 0 or degree > 21:
        return None
    power = rows[0][3] ** u * rows[1][3] ** v
    num, den = _root(power.numerator, degree), _root(power.denominator, degree)
    if num is None or den is None or max(abs(num), den) > 10**7:
        return None
    literal = str(num) if den == 1 else f"{num} / {den}"
    factors = [f"({row[1]})" + (f" ^ {abs(k)}" if abs(k) != 1 else "") for row, k in zip(rows, (u, v))]
    expr = (
        f"{factors[0]} * {factors[1]}"
        if min(u, v) > 0
        else f"{factors[0]} / {factors[1]}"
        if u > 0
        else f"{factors[1]} / {factors[0]}"
    )
    return degree, literal, expr


def _monomial(ctx, goal):
    names = []
    rows = []
    for h, expr, x, p, op, y, q, value in _EQUATION.findall(ctx):
        if x == y:
            return None
        if not names:
            names = [x, y]
        if set(names) != {x, y}:
            return None
        powers = {x: int(p or 1), y: (1 if op == "*" else -1) * int(q or 1)}
        rhs = Fraction(re.sub(r"\s+", "", value))
        if not rhs:
            return None
        rows.append((h, expr, tuple(powers[z] for z in names), rhs))
    if len(rows) != 2 or not any(re.search(rf"\b{re.escape(x)}\b", goal) for x in names):
        return None
    steps = [
        f"have hnz{i} : {x} ≠ 0 := by intro hz; norm_num [hz] at {rows[0][0]}"
        for i, x in enumerate(names)
    ]
    for j, x in enumerate(names):
        solved = _isolate(rows, j)
        if not solved:
            return None
        k, value, expr = solved
        steps.extend(
            [
                f"have hval{j} : {x} = {value} := by",
                f"  apply Odd.pow_injective (show Odd ({k} : Nat) from ⟨{k // 2}, rfl⟩)",
                f"  calc {x} ^ {k} = {expr} := by field_simp <;> ring",
                f"       _ = ({value} : ℝ) ^ {k} := by rw [{rows[0][0]}, {rows[1][0]}]; norm_num",
            ]
        )
    steps.append("norm_num [hval0, hval1]")
    return "\n".join(steps)


def _strict(term, rule, proof):
    """Construct the comparison term on an additive tree of square roots."""
    if isinstance(term, ast.Name) and term.id == "v":
        return proof
    if isinstance(term, ast.Call) and len(term.args) == 1:
        child = _strict(term.args[0], rule, proof)
        return f"(({rule} (by norm_num)).mpr {child})" if child else None
    if isinstance(term, ast.BinOp) and isinstance(term.op, ast.Add):
        a, b = _strict(term.left, rule, proof), _strict(term.right, rule, proof)
        if a and b:
            return f"(add_lt_add {a} {b})"
        if a:
            return f"(add_lt_add_of_lt_of_le {a} (le_refl _))"
        if b:
            return f"(add_lt_add_of_le_of_lt (le_refl _) {b})"
        return None
    if any(isinstance(t, ast.Name) and t.id == "v" for t in ast.walk(term)):
        return "(by first | (gcongr <;> assumption) | linarith)"
    return None


def _radical(ctx, goal):
    """Prove uniqueness by comparing at the proposed solution, in both directions.

    For the smaller argument the radicands can be negative. Each strict
    comparison only needs positivity at the known, numerically checkable endpoint.
    """
    target = re.fullmatch(rf"({_NAME})\s*=\s*({_NUM})", goal)
    if not target:
        return None
    x, value = target.groups()
    for h, formula in re.findall(rf"\(({_NAME})\s*:\s*(.*?)(?=\)\s*(?:$|\({_NAME}\s*:))", ctx):
        if formula.count("=") != 1 or not 2 <= formula.count("Real.sqrt") <= 6:
            continue
        expr, constant = (t.strip() for t in formula.split("="))
        if "Real.sqrt" in constant:
            expr, constant, h = constant, expr, f"{h}.symm"
        if not re.fullmatch(_NUM, constant):
            continue
        pattern = rf"\b{re.escape(x)}\b"
        evaluated, matches = re.subn(pattern, f"({value})", expr)
        if not matches or not re.fullmatch(r"[0-9 ()*+/\-]+", evaluated.replace("Real.sqrt", "")):
            continue
        # Parse only the shape. This never evaluates input. The allowed operators
        # have the same precedence here as in the restricted Lean expressions.
        tree = ast.parse(re.sub(pattern, "v", expr), mode="eval").body
        steps = [
            f"have heval : {evaluated} = ({constant} : ℝ) := by norm_num",
            f"rcases lt_trichotomy {x} ({value} : ℝ) with hlt | heq | hgt",
        ]
        for lower, upper, strict, equality in [
            (expr, evaluated, "Real.sqrt_lt_sqrt_iff_of_pos", f"{h}.trans heval.symm"),
            (evaluated, expr, "Real.sqrt_lt_sqrt_iff", f"heval.trans {h}.symm"),
        ]:
            if lower == evaluated:
                steps.append("· exact heq")
            cert = _strict(tree, strict, "hlt" if lower == expr else "hgt")
            if not cert:
                return None
            steps.extend(
                [
                    f"· have hcomp : ({lower} : ℝ) < {upper} :=",
                    "    " + cert,
                    f"  exact False.elim ((ne_of_lt hcomp) ({equality}))",
                ]
            )
        return "\n".join(steps)
    return None


def suggest(ctx: str, goal: str) -> list[str]:
    if len(ctx) + len(goal) > 2048 or not ("ℝ" in ctx or "Real" in ctx):
        return []
    ctx, goal = " ".join(ctx.split()), " ".join(goal.split())
    try:
        result = (
            _radical(ctx, goal)
            if "Real.sqrt" in ctx
            else _monomial(ctx, goal)
            if "^" in ctx and ctx.count("=") >= 2
            else None
        )
    except (SyntaxError, ValueError, ZeroDivisionError, RecursionError):
        return []
    return [result] if result else []

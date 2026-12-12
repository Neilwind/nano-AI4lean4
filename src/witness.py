"""Bounded, type-aware synthesis of existential witnesses. Lean checks the actual theorem."""

from __future__ import annotations

import ast
import itertools
import math
import re
import time
from fractions import Fraction
from .arithmetic import bindings, ID


def compile_term(node, typ):
    # Interpret a small mathematical grammar. No eval, calls or Python attribute access.
    if isinstance(node, ast.Constant) and type(node.value) is int and 0 <= node.value <= 10**8:
        return lambda _: node.value
    if isinstance(node, ast.Name):
        return lambda env: env[node.id]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub) and typ != "Nat":
        sub = compile_term(node.operand, typ)
        return lambda env: -sub(env)
    if not isinstance(node, ast.BinOp):
        raise ValueError
    left, right = compile_term(node.left, typ), compile_term(node.right, typ)
    op = node.op
    if isinstance(op, ast.Add):
        return lambda env: left(env) + right(env)
    if isinstance(op, ast.Sub):
        if typ == "Nat":
            return lambda env: max(0, left(env) - right(env))
        return lambda env: left(env) - right(env)
    if isinstance(op, ast.Mult):
        return lambda env: left(env) * right(env)
    if isinstance(op, ast.Mod) and typ != "Real":
        return lambda env: left(env) % abs(right(env))
    if isinstance(op, ast.Div):
        if typ == "Real":
            return lambda env: Fraction(left(env), right(env))
        if typ == "Nat":
            return lambda env: left(env) // right(env)
    if isinstance(op, ast.Pow) and isinstance(node.right, ast.Constant) and node.right.value <= 8:

        def power(env):
            x = left(env)
            if abs(x) > 10**12 or max(x.numerator.bit_length(), x.denominator.bit_length()) > 100:
                raise ValueError
            return x**node.right.value

        return power
    raise ValueError


def predicate(body, typ):
    def term(s):
        node = ast.parse(s.strip().replace("^", "**"), mode="eval").body
        if sum(1 for _ in ast.walk(node)) > 42:
            raise ValueError
        return compile_term(node, typ)

    ops = {
        "=": lambda a, b: a == b,
        "≠": lambda a, b: a != b,
        "<": lambda a, b: a < b,
        ">": lambda a, b: a > b,
        "≤": lambda a, b: a <= b,
        "≥": lambda a, b: a >= b,
        "∣": lambda a, b: b % a == 0 if a else b == 0,
    }
    checks = []
    for part in body.split("∧"):
        a, op, b = re.split("([=≠<>≤≥∣])", part)
        checks.append((term(a), ops[op], term(b)))

    def holds(env):
        try:
            return all(test(f(env), g(env)) for f, test, g in checks)
        except ZeroDivisionError:
            return False

    return holds


def literals(body, typ):
    nums = {int(x) for x in re.findall(r"\b\d{1,6}\b", body)}
    small = set(range(9))
    for x in nums:
        small.update((math.isqrt(x), x // 2, x))
    return sorted(small | ({-i for i in small} if typ != "Nat" else set()), key=lambda x: (abs(x), x))


def expressions(variables, body, typ):
    for v in variables:
        yield v
    if len(variables) == 2:
        x, y = variables
        for op in ("+", "-", "*"):
            yield f"{x} {op} {y}"
        yield f"{y} - {x}"
    values = literals(body, typ)[:30]
    for v in variables:
        for k in values:
            if k <= 0:
                continue
            for op in ("+", "-", "*", "/"):
                yield f"{v} {op} {k}"
            if typ != "Nat":
                yield f"{k} - {v}"
                yield f"-{v} - {k}"
        yield f"{v} ^ 2"
        yield f"{v} ^ 3"
        if typ != "Nat":
            yield f"-{v}"
    yield from map(str, values)


def generate(ctx, goal, deadline=None):
    if len(goal) > 260 or not goal.startswith(("∃", "∀")) or "∃" not in goal:
        return
    match = re.fullmatch(
        rf"(?:∀\s+({ID}(?:\s+{ID})?)\s*:\s*(Nat|Int|Real)\s*,\s*)?"
        rf"∃\s+({ID}(?:\s+{ID})?)\s*:\s*(Nat|Int|Real)\s*,\s*(.+)",
        goal,
    )
    if not match:
        return
    xs, xtype, ys, typ, body = match.groups()
    if xtype and xtype != typ:
        return
    vs = (xs or "").split()
    exist = ys.split()
    bound = dict(bindings(ctx))
    vs.extend(v for v, t in bound.items() if t == typ and re.search(rf"\b{re.escape(v)}\b", body))
    if len(vs) > 2 or len(set(vs + exist)) != len(vs + exist):
        return
    ok = predicate(body, typ)
    if not vs:
        # A finite search only proposes witnesses. It can never refute an existential.
        pool = list(dict.fromkeys([*literals(body, typ), *range(65)]))
        if typ == "Int":
            pool.extend(range(-1, -33, -1))
        for i, values in enumerate(itertools.islice(itertools.product(pool, repeat=len(exist)), 5600)):
            if i % 32 == 0 and deadline is not None and time.perf_counter() >= deadline:
                raise TimeoutError
            if ok(dict(zip(exist, values))):
                args = ", ".join(str(x) for x in values)
                yield f"exact ⟨{args}, by " + ("norm_num" if typ == "Real" else "decide") + "⟩"
                return
    elif len(exist) == 1:
        tests = [(i, j) for i, j in ((0, 0), (1, 2), (2, 1), (3, 5), (7, 4), (14, 29))]
        if typ != "Nat":
            tests.extend([(-2, 1), (4, -5)])
        samples = [dict(zip(vs, pair)) for pair in tests]
        for expr in expressions(vs, body, typ):
            if deadline is not None and time.perf_counter() >= deadline:
                raise TimeoutError
            value = compile_term(ast.parse(expr.replace("^", "**"), mode="eval").body, typ)
            if all(ok({**env, ys: value(env)}) for env in samples):
                prefix = f"intro {xs}\n" if xs else ""
                tac = "first | ring | linarith | nlinarith" if typ == "Real" else "first | omega | grind"
                yield prefix + f"refine ⟨{expr}, ?_⟩\n" + tac
                return


def suggest(ctx, goal, deadline=None):
    try:
        yield from generate(ctx, goal, deadline)
    except (KeyError, ValueError, SyntaxError, RecursionError, ArithmeticError):
        return

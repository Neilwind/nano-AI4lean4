"""Bounded Std certificates for congruences, divisibility and affine gcds."""

from __future__ import annotations

import ast
from itertools import product
from math import gcd
import re

from .arithmetic import bindings, ID

_NUM = r"[0-9]{1,7}"
_BINARY = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Pow: "^"}


def _parse(expr):
    """Parse a tiny arithmetic fragment. Never evaluate input or use Python's identifier normalization."""
    if len(expr) > 140 or not re.fullmatch(r"[\w' (+*^)-]+", expr) or "**" in expr:
        raise ValueError
    names = []

    def replace(match):
        names.append(match[0])
        return f"v{len(names) - 1}"

    raw = re.sub(ID, replace, expr.strip()).replace("^", "**")
    tree = ast.parse(raw, mode="eval")

    def convert(node):
        if isinstance(node, ast.Name) and re.fullmatch(r"v[0-9]{1,3}", node.id):
            return names[int(node.id[1:])]
        if isinstance(node, ast.Constant) and type(node.value) is int and node.value < 10**7:
            return str(node.value)
        if isinstance(node, ast.BinOp) and type(node.op) in _BINARY:
            op = _BINARY[type(node.op)]
            a, b = convert(node.left), convert(node.right)
            if op == "^" and not (isinstance(b, str) and b.isdecimal() and 1 <= int(b) <= 12):
                raise ValueError
            return op, a, b
        raise ValueError

    if sum(isinstance(n, ast.BinOp) for n in ast.walk(tree)) > 10:
        raise ValueError
    return convert(tree.body)


def _term(tree):
    if isinstance(tree, str):
        return tree
    op, a, b = tree
    return f"({_term(a)} {op} {_term(b)})"


def _divides(hyps, d, tree):
    """Find a path of divisibility witnesses, then lift it through the syntax tree."""
    typ = hyps.get(d)
    if typ not in ("Nat", "Int"):
        return None
    edges = []
    for name, value in hyps.items():
        match = re.fullmatch(rf"({ID})\s*∣\s*({ID})", value)
        if match:
            edges.append((*match.groups(), name))
    if len(edges) > 32:
        return None
    known = {d: f"{typ}.dvd_refl {d}"}
    for _ in range(6):
        new = {}
        for a, b, name in edges:
            if b not in known and a in known:
                new[b] = name if a == d else f"{typ}.dvd_trans ({known[a]}) {name}"
        if not new:
            break
        known.update(new)

    def derive(t):
        if isinstance(t, str):
            return known.get(t)
        op, x, y = t
        left, right = derive(x), derive(y)
        if op in ("+", "-") and left and right:
            fn = "add" if op == "+" else "sub"
            return f"{typ}.dvd_{fn} ({left}) ({right})"
        if op in ("*", "^") and (left or right):
            side = "left" if op == "^" or not left else "right"
            if typ == "Nat":
                proof = f"Nat.dvd_mul_{side}_of_dvd ({left or right}) _"
            else:
                source = "right" if side == "left" else "left"
                proof = f"Int.dvd_mul_of_dvd_{source} ({left or right})"
            if op == "^":
                return f"show {d} ∣ {_term(t)} by rw [{typ}.pow_succ]; exact {proof}"
            return f"show {d} ∣ {_term(t)} from {proof}"
        return None

    answer = derive(tree)
    return f"exact {answer}" if answer else None


def _affine_gcd(hyps, goal):
    """Cancel the variable with primitive multipliers and certify the resulting divisor."""
    m = re.fullmatch(rf"Nat\.gcd\s+(\([^()]+\)|{ID})\s+(\([^()]+\)|{ID})\s*([=≤<])\s*({_NUM})", goal)
    if not m:
        return None
    a, b, rel, limit = m.groups()
    linear = rf"(?:({_NUM})\s*\*\s*)?({ID})(?:\s*\+\s*({_NUM}))?"
    left = re.fullmatch(linear, a.strip("() "))
    right = re.fullmatch(linear, b.strip("() "))
    if not left or not right or left[2] != right[2] or hyps.get(left[2]) != "Nat":
        return None
    k, u = int(left[1] or 1), int(left[3] or 0)
    j, v = int(right[1] or 1), int(right[3] or 0)
    if not k or not j:
        return None
    g = gcd(k, j)
    p, q = j // g, k // g
    diff = p * u - q * v
    c = abs(diff)
    if not c or c > int(limit) - (rel == "<"):
        return None
    if rel == "=" and (c != int(limit) or any(t % c for t in (k, u, j, v))):
        return None
    lhs = f"Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left {a} {b}) {p}"
    rhs = f"Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right {a} {b}) {q}"
    x, y = f"{p} * {a}", f"{q} * {b}"
    if diff < 0:
        lhs, rhs, x, y = rhs, lhs, y, x
    if rel != "=":
        finish = "have := Nat.le_of_dvd (by decide) hdelta\nomega"
    elif c == 1:
        finish = "exact Nat.eq_one_of_dvd_one hdelta"
    else:
        finish = "exact Nat.dvd_antisymm hdelta (Nat.dvd_gcd (by omega) (by omega))"
    return (
        f"have hdelta := Nat.dvd_sub ({lhs}) ({rhs})\n"
        f"rw [show {x} - {y} = {c} by omega] at hdelta\n" + finish
    )


def _gcd_sum(hyps, goal):
    for name, val in hyps.items():
        m = re.fullmatch(rf"Nat\.gcd\s+({ID})\s+({ID})\s*=\s*({_NUM})", val)
        if not m:
            continue
        a, b, value = m.groups()
        if a == b or not int(value) or not (a in goal or b in goal):
            continue
        total = rf"(?:{a}\s*\+\s*{b}|{b}\s*\+\s*{a})"
        eq = rf"(?:{total}\s*=\s*({_NUM})|({_NUM})\s*=\s*{total})"
        if not any((s := re.fullmatch(eq, v)) and int(s[1] or s[2]) > int(value) for v in hyps.values()):
            continue
        lines = [f"have hdiv := Nat.gcd_dvd {a} {b}", f"rw [{name}] at hdiv"]
        for x, y, side in ((a, b, "left"), (b, a, "right")):
            if any(re.fullmatch(rf"(?:0|{y})\s*<\s*{x}|{x}\s*>\s*(?:0|{y})", v) for v in hyps.values()):
                continue
            lines += [
                f"have hpos_{side} : {x} ≠ 0 := by",
                "  intro hz",
                f"  rw [hz, Nat.gcd_zero_{side}] at {name}",
                "  omega",
            ]
        return "\n".join([*lines, "omega"])
    return None


def _int_power(m):
    return f"""have hpow (x : Int) (k : Nat) : x ^ k % {m} = (x % {m}) ^ k % {m} := by
  induction k with
  | zero => simp only [Int.pow_zero]
  | succ k ih =>
    rw [Int.pow_succ, Int.mul_emod, ih, Int.pow_succ,
        Int.mul_emod ((x % {m}) ^ k) (x % {m}), Int.emod_emod]"""


def _residues(hyps, goal):
    """Push residues down to leaves, then check a finite table with Lean's decide."""
    dvd = re.fullmatch(r"([0-9]{1,2})\s*∣\s*(.+)", goal)
    if dvd:
        modulus = int(dvd[1])
        tree = _parse(dvd[2])
        # Nat subtraction is truncated. Proving equal residues of the operands
        # implies divisibility in both possible orders, without distributing %.
        if isinstance(tree, tuple) and tree[0] == "-":
            terms, allowed = tree[1:], []
        else:
            terms, allowed = [tree], [0]
    else:
        parts = [
            re.fullmatch(r"(.+?)\s*%\s*([0-9]{1,2})\s*=\s*([0-9]{1,2})", p.strip())
            for p in goal.split("∨")
        ]
        if not all(parts) or len(parts) > 6 or len({(p[1], p[2]) for p in parts}) != 1:
            return None
        terms = [_parse(parts[0][1])]
        modulus = int(parts[0][2])
        allowed = [int(p[3]) for p in parts]
    variables = sorted(set(re.findall(ID, " ".join(map(_term, terms)))))
    if not 1 <= len(variables) <= 2 or modulus < 2 or modulus ** len(variables) > 36:
        return None
    typ = hyps.get(variables[0])
    if typ not in ("Nat", "Int") or any(hyps.get(x) != typ for x in variables):
        return None
    if not any(isinstance(t, tuple) for t in terms):
        return None
    names = {x: f"j{i}" for i, x in enumerate(variables)}
    rules = {}
    m = modulus
    suffix = "emod" if typ == "Int" else "mod"

    def lower(t):
        if isinstance(t, str):
            if t in names:
                return f"({names[t]} : {typ})" if typ == "Int" else names[t]
            return f"(({t} : {typ}) % {m})"
        op, a, b = t
        if op == "-" and typ == "Nat":
            raise ValueError
        lemma = {"+": "add", "-": "sub", "*": "mul", "^": "pow"}[op]
        rule = f"{typ}.{lemma}_{suffix}"
        rule = f"{rule} {_term(a)} {_term(b)} {m}" if rule != "Int.pow_emod" else f"hpow {_term(a)} {b}"
        rules[rule] = len(_term(t))
        left = lower(a)
        right = b if op == "^" else lower(b)
        return f"(({left} {op} {right}) % {m})"

    def residue(t, vals):
        if isinstance(t, str):
            return vals[t] if t in vals else int(t) % m
        op, a, b = t
        x = residue(a, vals)
        if op == "^":
            return pow(x, int(b), m)
        y = residue(b, vals)
        return (x + y if op == "+" else x - y if op == "-" else x * y) % m

    def prop(atoms):
        if allowed:
            return " ∨ ".join(f"{atoms[0]} = {i}" for i in allowed)
        return f"{atoms[0]} = {atoms[1]}"

    table = prop([lower(t) for t in terms])
    conditions = []
    for value in hyps.values():
        res = re.fullmatch(rf"({ID})\s*%\s*({_NUM})\s*=\s*({_NUM})", value)
        div = re.fullmatch(rf"({_NUM})\s*∣\s*({ID})", value)
        if res:
            var, mod, rhs = res[1], int(res[2]), int(res[3])
        elif div:
            var, mod, rhs = div[2], int(div[1]), 0
        else:
            continue
        # At a multiple of the premise modulus, feasibility depends only on the residue.
        if var in names and 0 <= rhs < mod and m % mod == 0 and len(conditions) < 4:
            conditions.append((var, mod, rhs))
    for point in product(range(m), repeat=len(variables)):
        row = dict(zip(variables, point))
        if any(row[x] % k != r for x, k, r in conditions):
            continue
        values = [residue(t, row) for t in terms]
        valid = values[0] in allowed if allowed else values[0] == values[1]
        if not valid:
            return None
    target = prop([f"({_term(t)} : {typ}) % {m}" for t in terms])
    quant = "".join(f"∀ {v} : Nat, {v} < {m} → " for v in names.values())
    quant += "".join(f"{names[x]} % {k} = {r} → " for x, k, r in conditions)
    args = []
    for x in variables:
        arg = f"({x} % {m})" + (".toNat" if typ == "Int" else "")
        args.append(f"{arg} (by omega)")
    args += ["(by omega)"] * len(conditions)
    proof = []
    if any(r.startswith("hpow ") for r in rules):
        proof.append(_int_power(m))
    proof.append(f"have htab : {quant}{table} := by decide")
    proof.append("have hrow := htab " + " ".join(args))
    if typ == "Int":
        proof.extend(
            f"rw [Int.toNat_of_nonneg (show 0 ≤ {x} % {m} by omega)] at hrow" for x in variables
        )
    steps = ", ".join(sorted(rules, key=rules.get, reverse=True))
    proof.extend([f"have hres : {target} := by", f"  rw [{steps}]", "  exact hrow"])
    proof.append("omega" if dvd else "exact hres")
    return "\n".join(proof)


def suggest(ctx, goal):
    if (
        not ctx
        or len(goal) > 260
        or ("Nat.gcd" not in ctx + goal and "%" not in goal and "∣" not in goal)
    ):
        return
    hyps = dict(bindings(ctx))
    candidate = None
    try:
        if "Nat.gcd" in goal:
            candidate = _affine_gcd(hyps, goal)
        elif "∣" in goal or "%" in goal:
            m = re.fullmatch(rf"({ID})\s*∣\s*(.+)", goal)
            if m:
                candidate = _divides(hyps, m[1], _parse(m[2]))
            elif "^" in goal or re.search(rf"{ID}\s*\*\s*(?:{ID}|\()", goal):
                candidate = _residues(hyps, goal)
        elif "Nat.gcd" in ctx:
            candidate = _gcd_sum(hyps, goal)
    except (ValueError, SyntaxError, RecursionError, IndexError):
        return
    if candidate:
        yield candidate

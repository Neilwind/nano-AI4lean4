"""Compositional polynomial residue certificates for small moduli and exponents."""

import ast
import re


def polynomial(hyps, goal):
    """Compute residues by repeated squaring; each step is checked by Lean."""
    match = re.fullmatch(r"(.+?)\s*%\s*([0-9]{1,8})\s*=\s*([0-9]{1,8})", goal)
    if not match or not ("^" in goal or re.search(r"\w+\s*\*\s*[^\W\d]", goal)):
        return None
    expr, modulus, rhs = match.groups()
    m = int(modulus)
    if m < 2 or len(expr) > 220:
        return None
    residues = {}
    for name, h in hyps.items():
        a = re.fullmatch(rf"([^\W\d_]\w*)\s*%\s*{m}\s*=\s*([0-9]{{1,8}})", h)
        if a:
            residues[a[1]] = (int(a[2]), name)
    if not residues:
        return None
    domain = "Int" if "Int" in hyps.values() else "Nat"
    suffix = "emod" if domain == "Int" else "mod"
    steps = []

    def op(left, right, symbol, term=None, extra=""):
        a, b = left[1], right[1]
        val = (a + b if symbol == "+" else a * b) % m
        lemma = "add" if symbol == "+" else "mul"
        text = f"({left[0]} {symbol} {right[0]})"
        term = term or text
        label = f"nres{len(steps)}"
        rules = [f"{domain}.{lemma}_{suffix}"]
        rules.extend(dict.fromkeys(t for t in (left[2], right[2]) if t))
        steps.append(
            f"have {label} : ({term} : {domain}) % {m} = {val} := by\n"
            f"  {extra}rw [{', '.join(rules)}] <;> decide"
        )
        return term, val, label

    def power(base, n):
        if n == 1:
            return base
        left = power(base, n - 1 if n % 2 else n // 2)
        right = base if n % 2 else left
        term = f"({base[0]} ^ {n})"
        change = f"rw [show ({term} : {domain}) = {left[0]} * {right[0]} by grind]\n  "
        return op(left, right, "*", term, change)

    def parse(node):
        if isinstance(node, ast.Name):
            v, h = residues[node.id]
            return node.id, v, h
        if isinstance(node, ast.Constant) and type(node.value) is int and 0 <= node.value < 10**10:
            return str(node.value), node.value % m, None
        if isinstance(node, ast.BinOp):
            a = parse(node.left)
            if isinstance(node.op, (ast.Add, ast.Mult)):
                return op(a, parse(node.right), "+" if isinstance(node.op, ast.Add) else "*")
            if isinstance(node.op, ast.Pow) and isinstance(node.right, ast.Constant):
                n = node.right.value
                if type(n) is int and 1 <= n <= 12:
                    return power(a, n)
        raise ValueError("unsupported expression")

    try:
        _, value, name = parse(ast.parse(expr.strip().replace("^", "**"), mode="eval").body)
    except (KeyError, ValueError, SyntaxError, RecursionError):
        return None
    if value != int(rhs) or not name or len(steps) > 12:
        return None
    return "\n".join([*steps, f"exact {name}"])

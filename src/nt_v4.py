"""Additional Std proof constructors. All arithmetic certificates are rechecked by Lean."""

from __future__ import annotations

from math import comb
import re

from .arithmetic import ID, bindings
from .nt_v3 import _int_power, _parse


def _poly(tree, var):
    """Small nonnegative univariate polynomials in ascending coefficient order."""
    if isinstance(tree, str):
        if tree == var:
            return [0, 1]
        if tree.isdecimal():
            return [int(tree)]
        raise ValueError

    op, a, b = tree
    left = _poly(a, var)
    right = _poly(b, var)
    if op == "+":
        length = max(len(left), len(right))
        return [
            x + y for x, y in zip(left + [0] * (length - len(left)), right + [0] * (length - len(right)))
        ]
    if op not in ("*", "^"):
        raise ValueError
    out = left
    for _ in range(int(b) - 1 if op == "^" else 1):
        factor = left if op == "^" else right
        if len(out) + len(factor) > 8:
            raise ValueError
        new = [0] * (len(out) + len(factor) - 1)
        for i, x in enumerate(out):
            for j, y in enumerate(factor):
                new[i + j] += x * y
                if new[i + j] > 10**7:
                    raise ValueError
        out = new
    return out


def _render(coeff, x):
    terms = []
    for degree, c in enumerate(coeff):
        if not c:
            continue
        atom = x if degree == 1 else f"{x} ^ {degree}"
        terms.append(str(c) if not degree else atom if c == 1 else f"{c} * {atom}")
    return "(" + " + ".join(reversed(terms)) + ")"


def _poly_gcd(hyps, goal):
    match = re.fullmatch(
        rf"Nat\.gcd\s+(\([^()]+\)|{ID})\s+(\([^()]+\)|{ID})\s*([=≤<])\s*([0-9]{{1,7}})", goal
    )
    if not match:
        return None
    a, b, rel, rhs = match.groups()
    names = set(re.findall(ID, a + " " + b))
    if len(names) != 1:
        return None
    x = names.pop()
    if hyps.get(x) != "Nat":
        return None
    f, g = _poly(_parse(a), x), _poly(_parse(b), x)
    fa, gb = "hdiv.1", "hdiv.2"
    if len(g) > len(f):
        a, b, f, g, fa, gb = b, a, g, f, gb, fa
    if len(f) <= 2 or len(g) < 2 or not f[-1] or not g[-1]:
        return None
    q = [0] * (len(f) - len(g) + 1)
    # Exact polynomial division with nonnegative quotient and constant remainder.
    for i in reversed(range(len(q))):
        q[i], rem = divmod(f[i + len(g) - 1], g[-1])
        if rem or q[i] < 0:
            return None
        for j, c in enumerate(g):
            f[i + j] -= q[i] * c
    c = f[0]
    if any(f[1:]) or c <= 0 or c > int(rhs) - (rel == "<") or (rel == "=" and c != 1):
        return None
    if rel == "=" and int(rhs) != 1:
        return None
    term = _render(q, x)
    end = (
        "exact Nat.eq_one_of_dvd_one hd" if rel == "=" else "have := Nat.le_of_dvd (by decide) hd\nomega"
    )
    return f"""have hdiv := Nat.gcd_dvd {match[1]} {match[2]}
have hd := Nat.dvd_sub {fa} (Nat.dvd_mul_left_of_dvd {gb} {term})
have hp : {a} = {term} * {b} + {c} := by grind
rw [show {a} - {term} * {b} = {c} by omega] at hd
{end}"""


def _coprime(hyps, goal):
    for h, hyp in hyps.items():
        pair = re.fullmatch(rf"Nat\.gcd\s+({ID})\s+({ID})\s*=\s*1", hyp)
        base = f"(Nat.coprime_iff_gcd_eq_one.mpr {h})"
        if not pair:
            pair = re.fullmatch(rf"Nat\.Coprime\s+({ID})\s+({ID})", hyp)
            base = h
        if not pair:
            continue
        for x, y, co in ((pair[1], pair[2], base), (pair[2], pair[1], f"{base}.symm")):
            if hyps.get(x) != "Nat" or hyps.get(y) != "Nat":
                continue
            unit = re.fullmatch(rf"{x}\s*=\s*1", goal)
            dvd = re.fullmatch(rf"{x}\s*∣\s*({ID})", goal)
            if not (unit or dvd):
                continue
            for d, value in hyps.items():
                if unit:
                    m = re.fullmatch(rf"{x}\s*∣\s*{y}(?:\s*\^\s*({ID}|[0-9]{{1,6}}))?", value)
                    if m:
                        witness = f"({co}.pow_right {m[1]})" if m[1] else co
                        return f"exact {witness}.eq_one_of_dvd {d}"
                else:
                    for side, left, right in (("left", y, dvd[1]), ("right", dvd[1], y)):
                        if re.fullmatch(rf"{x}\s*∣\s*{left}\s*\*\s*{right}", value):
                            return f"exact {co}.dvd_of_dvd_mul_{side} {d}"
    return None


def _nearest_multiple(hyps, goal):
    m = re.fullmatch(rf"({ID})\s*=\s*([0-9]{{1,6}})\s*\*\s*({ID})", goal)
    if not m:
        return None
    a, k, b = m.groups()
    if hyps.get(a) != "Nat" or hyps.get(b) != "Nat":
        return None
    for h, hyp in hyps.items():
        if re.fullmatch(rf"Nat\.lcm\s+{a}\s+{b}\s*=\s*{a}", hyp):
            witness = f"Nat.lcm_eq_left_iff_dvd.mp {h}"
        elif re.fullmatch(rf"Nat\.lcm\s+{b}\s+{a}\s*=\s*{a}", hyp):
            witness = f"Nat.lcm_eq_right_iff_dvd.mp {h}"
        elif re.fullmatch(rf"{b}\s*∣\s*{a}", hyp):
            witness = h
        else:
            continue
        return f"""have hd := {witness}
have hzero := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub (Nat.dvd_mul_left {b} {k}) hd) (by omega)
omega"""
    return None


def _power_mod(hyps, goal):
    """Turn nonlinear powers into linear residue facts whenever x^d = x mod m."""
    match = re.search(r"%\s*([0-9]{1,2})\s*=|^([0-9]{1,2})\s*∣", goal)
    if not match:
        return None
    m = int(match[1] or match[2])
    if not 2 <= m <= 12:
        return None
    terms = {}
    for hyp in hyps.values():
        for x, d in re.findall(rf"({ID})\s*\^\s*([2-9])\b", hyp):
            typ = hyps.get(x)
            if (
                typ in ("Int", "Nat")
                and re.search(rf"\b{x}\b", goal)
                and all(pow(i, int(d), m) == i for i in range(m))
            ):
                terms.setdefault((typ, d), set()).add(x)
    if not terms or sum(map(len, terms.values())) > 5:
        return None
    proof = [_int_power(m)] if any(t == "Int" for t, d in terms) else []
    for j, ((typ, d), xs) in enumerate(terms.items()):
        var = "(i : Int)" if typ == "Int" else "i"
        arg = f"(x % {m})" + (".toNat" if typ == "Int" else "")
        rule = "hpow" if typ == "Int" else "Nat.pow_mod"
        proof.extend(
            [
                f"have hred{j} (x : {typ}) : x ^ {d} % {m} = x % {m} := by",
                f"  have ht : ∀ i : Nat, i < {m} → {var} ^ {d} % {m} = {var} := by decide",
                f"  have hr := ht {arg} (by omega)",
            ]
        )
        if typ == "Int":
            proof.append("  rw [Int.toNat_of_nonneg (by omega)] at hr")
        proof += [f"  rw [{rule}]", "  exact hr"]
        proof.extend(f"have hterm{j}_{i} := hred{j} {x}" for i, x in enumerate(sorted(xs)))
    return "\n".join([*proof, "omega"])


def _exponential(hyps, goal):
    """Induct after shifting far enough for all coefficients of the step gap to be nonnegative."""
    match = re.fullmatch(
        rf"({ID})\s*\^\s*([2-5])\s*≤\s*([2-9])\s*\^\s*\1(?:\s*∨\s*\1\s*=\s*([0-9]{{1,2}}))?", goal
    )
    if not match or hyps.get(match[1]) != "Nat":
        return None
    n, deg, base, exc = match.groups()
    d, b = int(deg), int(base)
    for shift in range(1, 33):
        gap = [comb(d, j) * (b * shift ** (d - j) - (shift + 1) ** (d - j)) for j in range(d + 1)]
        if min(gap) >= 0 and shift**d <= b**shift:
            break
    else:
        return None
    violations = [i for i in range(shift) if i**d > b**i and str(i) != exc]
    lower = max(violations, default=-1) + 1
    if lower and not any(
        re.fullmatch(rf"(?:[0-9]{{1,5}}\s*[≤<]\s*{n}|{n}\s*[≥>]\s*[0-9]{{1,5}})", v)
        for v in hyps.values()
    ):
        return None
    table = re.sub(rf"\b{n}\b", "j", goal)
    choose = "left\n" if exc else ""
    return f"""have ht (i : Nat) : (i+{shift})^{d} ≤ {b}^(i+{shift}) := by
  induction i with
  | zero => decide
  | succ i ih =>
    have he : (i+{shift}).succ^{d} + {_render(gap, "i")} = {b}*(i+{shift})^{d} := by rw [Nat.succ_eq_add_one]; grind
    rw [show i.succ+{shift} = (i+{shift}).succ by omega, Nat.pow_succ {b}, Nat.mul_comm _ {b}]
    omega
by_cases hsmall : {n} < {shift}
· have htab : ∀ j : Nat, j < {shift} → {lower} ≤ j → {table} := by decide
  exact htab {n} hsmall (by omega)
{choose}have hbig := ht ({n}-{shift})
rw [show {n}-{shift}+{shift} = {n} by omega] at hbig
exact hbig"""


def suggest(ctx, goal):
    if (
        not ctx
        or len(goal) > 240
        or not any(x in ctx + goal for x in ("Nat.gcd", "Nat.lcm", "Nat.Coprime", "∣", "^"))
    ):
        return
    hyps = dict(bindings(ctx))
    try:
        if "Nat.gcd" in goal:
            proposal = _poly_gcd(hyps, goal)
        elif "Nat.Coprime" in ctx or "Nat.gcd" in ctx and "∣" in ctx:
            proposal = _coprime(hyps, goal)
        elif ("%" in goal or "∣" in goal) and "^" in ctx:
            proposal = _power_mod(hyps, goal)
        elif "^" in goal and "≤" in goal:
            proposal = _exponential(hyps, goal)
        elif "Nat.lcm" in ctx or "∣" in ctx:
            proposal = _nearest_multiple(hyps, goal)
        else:
            return
    except (ValueError, SyntaxError, RecursionError, IndexError):
        return
    if proposal:
        yield proposal

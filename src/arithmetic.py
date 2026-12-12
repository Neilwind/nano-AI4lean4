"""Small certificates for elementary arithmetic. Only Lean can accept an inference."""

from __future__ import annotations
from itertools import combinations
from math import gcd, isqrt, lcm
import re

ID = r"[^\W\d_][\w']*"
ARG = rf"(?:{ID}|[0-9]{{1,9}})"
N = r"([0-9]{1,10})"
PAIR = rf"({ARG})\s+({ARG})"


def bindings(ctx):
    """Conservatively read top-level named, explicitly typed binders."""
    start = depth = 0
    for i, char in enumerate(ctx):
        if char in "({[":
            if not depth:
                start = i + 1
            depth += 1
        elif char in ")}]":
            depth -= 1
            if depth == 0:
                names, sep, value = ctx[start:i].partition(":")
                if sep:
                    for n in names.split():
                        if re.fullmatch(ID, n):
                            yield n, value.strip()


def root_bound(n, degree):
    """Least natural k with k^degree >= n. No floating-point rounding."""
    lo, hi = 0, n
    while lo < hi:
        mid = (lo + hi) // 2
        if pow(mid, degree) >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


def factor_certificate(a, b, p, goal, product, divisor=None):
    """Check only divisors up to sqrt(p); Lean proves the symmetric reduction."""
    bound = isqrt(p) + 1
    if bound > 100 or p == 0 or a == b or a.isdecimal() or b.isdecimal():
        return None
    if not re.fullmatch(rf"(?:{N}\s*(?:<|≤|=)\s*)?{a}\s*\+\s*{b}(?:\s*(?:>|≥|=)\s*{N})?", goal):
        return None
    table = re.sub(rf"\b{a}\b", "i", goal)
    table = re.sub(rf"\b{b}\b", f"({p} / i)", table)
    lower = 1 if divisor else 2
    lines = [product, f"have hp : {a} * {b} = {p} := by omega"]
    if divisor:
        g = divisor
        lines += [
            f"have hd := Nat.gcd_dvd {a} {b}",
            f"have hleft : {g} ∣ {a} := by omega",
            f"have hright : {g} ∣ {b} := by omega",
        ]
    cond = f"{divisor} ∣ i → " if divisor else ""
    lines += [
        f"have htab : ∀ i : Nat, i < {bound} → {lower} ≤ i → i ∣ {p} → {cond}{table} := by decide",
        f"rcases Nat.le_total {a} {b} with hle | hle",
    ]
    for x, y, dvd in ((a, b, "hleft"), (b, a, "hright")):
        lines.extend(
            [
                f"· have he : {x} * {y} = {p} := by "
                + ("exact hp" if x == a else "rw [Nat.mul_comm, hp]"),
                f"  have hs : {x} * {x} ≤ {p} := he ▸ Nat.mul_le_mul_left {x} hle",
                f"  have hb : {x} < {bound} := by",
                "    apply Nat.lt_of_not_le",
                "    intro hbad",
                "    have := Nat.mul_le_mul hbad hbad",
                "    omega",
                f"  have hx : {x} ≠ 0 := by intro hz; rw [hz, Nat.zero_mul] at he; contradiction",
                f"  have hv := htab {x} hb (by omega) (he ▸ Nat.dvd_mul_right {x} {y})"
                + (" " + dvd if divisor else ""),
                "  rw [← he, Nat.mul_div_cancel_left _ (by omega)] at hv",
                "  omega",
            ]
        )
    return "\n".join(lines)


def gcd_plans(hyps, goal):
    matches = {"gcd": [], "lcm": []}
    for name, h in hyps.items():
        m = re.fullmatch(rf"Nat\.(gcd|lcm)\s+{PAIR}\s*=\s*{N}", h)
        if m:
            op, a, b, value = m.groups()
            matches[op].append((name, a, b, int(value)))
    for hn, a, b, g in matches["gcd"]:
        use = [
            f"have hA := Nat.gcd_dvd_left {a} {b}",
            f"have hB := Nat.gcd_dvd_right {a} {b}",
            f"rw [{hn}] at hA hB",
        ]
        prod = f"have hprod := Nat.gcd_mul_lcm {a} {b}"
        for hl, c, d, v in matches["lcm"]:
            if (a, b) != (c, d):
                continue
            line = f"{prod}\nrw [{hn}, {hl}] at hprod"
            if a.isdecimal() or b.isdecimal():
                yield line + "\nomega"
            else:
                yield factor_certificate(a, b, g * v, goal, "\n".join([*use, line]), g)
        if f"Nat.lcm {a} {b}" in goal and g > 0 and g <= 10000:
            # Lift the minimum residues compatible with gcd into a product bound.
            lo, periods = [], []
            for x in (a, b):
                start, period = 0, 0
                for h in hyps.values():
                    mm = re.search(rf"\b{x}\s*%\s*{N}\s*=\s*{N}", h)
                    if mm:
                        mod, res = map(int, mm.groups())
                        if 0 < mod <= 2000:
                            period = lcm(g, mod)
                            start = next((k for k in range(g, period + 1, g) if k % mod == res), 0)
                lo.append(start)
                periods.append(period)
            if all(lo):
                proof = [*use, prod, f"rw [{hn}] at hprod"]
                if gcd(*lo) != g:
                    u, v = lo
                    proof += [
                        f"have hbad : ¬ ({a} = {u} ∧ {b} = {v}) := by",
                        "  rintro ⟨hu, hv⟩",
                        f"  rw [hu, hv] at {hn}",
                        f"  exact (by decide : Nat.gcd {u} {v} ≠ {g}) {hn}",
                        f"have hs : {u + periods[0]} ≤ {a} ∨ {v + periods[1]} ≤ {b} := by omega",
                        "rcases hs with h | h",
                        f"· have := Nat.mul_le_mul h (show {v} ≤ {b} by omega)",
                        "  omega",
                        f"· have := Nat.mul_le_mul (show {u} ≤ {a} by omega) h",
                        "  omega",
                    ]
                else:
                    proof += [
                        f"have hmul := Nat.mul_le_mul (show {lo[0]} ≤ {a} by omega) (show {lo[1]} ≤ {b} by omega)",
                        "omega",
                    ]
                yield "\n".join(proof)
        if "∣" in goal or "%" in goal:
            yield "\n".join([*use, "omega"])
    # A common divisor divides any nonnegative integral linear combination.
    m = re.fullmatch(
        rf"Nat\.gcd\s+(\(\s*({ID})\s*\+\s*{N}\s*\))\s+(\(\s*{N}\s*\*\s*\2\s*\+\s*{N}\s*\))\s*≤\s*{N}",
        goal,
    )
    if m:
        a, _, u, b, c, v, lim = m.groups()
        diff = int(c) * int(u) - int(v)
        if 0 < abs(diff) <= int(lim):
            t = f"Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left {a} {b}) {c}"
            k = f"Nat.gcd_dvd_right {a} {b}"
            left, right = (t, k) if diff > 0 else (k, t)
            delta = f"{c} * {a} - {b}" if diff > 0 else f"{b} - {c} * {a}"
            yield (
                f"have hd := Nat.dvd_sub ({left}) ({right})\n"
                f"have he : {delta} = {abs(diff)} := by omega\n"
                "rw [he] at hd\nhave := Nat.le_of_dvd (by decide) hd\nomega"
            )


def powers(hyps, goal):
    witnesses = []
    for name, h in hyps.items():
        # Bound a single-variable polynomial from a positive power term, then
        # certify the entire finite implication instead of guessing a root.
        poly = re.fullmatch(rf"([^=]{{1,120}})\s*=\s*{N}", h)
        if poly and "+" in poly[1]:
            term = re.search(rf"\b({ID})\s*\^\s*([2-9])\b", poly[1])
            if term and hyps.get(term[1]) in ("Nat", "ℕ"):
                var, d = term.groups()
                b = root_bound(int(poly[2]) + 1, int(d))
                variables = set(re.findall(ID, h + " " + goal))
                if b <= 64 and variables == {var}:
                    yield f"""have hb : {var} < {b} := by
  apply Nat.lt_of_not_le
  intro hlo
  have := Nat.pow_le_pow_left hlo {d}
  omega
have ht : ∀ {var} : Nat, {var} < {b} → ({h}) → ({goal}) := by decide
exact ht {var} hb {name}"""
        m = re.fullmatch(rf"(.{{1,120}})\s*\^\s*([1-9][0-9]?)\s*=\s*{N}", h)
        if m:
            expr, d, total = m.groups()
            r = root_bound(int(total), int(d))
            if r ** int(d) == int(total):
                yield (
                    f"have he : ({expr}) ^ {d} = {r} ^ {d} := by rw [{name}] <;> decide\n"
                    f"have := (Nat.pow_left_inj (by decide : ({d} : Nat) ≠ 0)).mp he\nomega"
                )
        m = re.fullmatch(rf"∃\s*({ID})\s*(?::\s*Nat)?\s*,\s*\1\s*\^\s*([2-9])\s*=\s*({ID})", h)
        if m:
            witnesses.append((name, int(m[2]), m[3]))
    for (ha, d, x), (hb, e, y) in combinations(witnesses, 2):
        lim = re.fullmatch(rf"{N}\s*≤\s*{x}", goal)
        if x != y or not lim:
            continue
        bound = int(lim[1])
        a, b = root_bound(bound, d), root_bound(bound, e)
        if a * b > 450:
            continue
        yield f"""apply Nat.le_of_not_lt
intro hlt
obtain ⟨u, hu⟩ := {ha}
obtain ⟨v, hv⟩ := {hb}
have hu' : u < {a} := (Nat.pow_lt_pow_iff_left (by decide : ({d} : Nat) ≠ 0)).mp (by rw [hu]; omega)
have hv' : v < {b} := (Nat.pow_lt_pow_iff_left (by decide : ({e} : Nat) ≠ 0)).mp (by rw [hv]; omega)
have ht : ∀ i : Nat, i < {a} → ∀ j : Nat, j < {b} → i ^ {d} = j ^ {e} → i ^ {d} ≤ 1 := by decide
have := ht u hu' v hv' (hu.trans hv.symm)
omega"""


def finite_lower(hyps, goal):
    """Refute a small counterexample with a closed bounded universal check."""
    m = re.fullmatch(rf"{N}\s*≤\s*({ID})", goal)
    if not m or not 1 < int(m[1]) <= 96:
        return
    limit, x = m.groups()
    if hyps.get(x) not in ("Nat", "ℕ"):
        return
    terms, proofs, steps = [], [], []
    definitions = {}
    for name, h in hyps.items():
        if re.fullmatch(rf"(?:[0-9]{{1,8}}\s*[<≤]\s*{x}|{x}\s*[>≥]\s*[0-9]{{1,8}})", h):
            terms.append(h)
            proofs.append(name)
        f = re.fullmatch(rf"∀\s*({ID})(?:\s*:\s*Nat)?\s*,\s*({ID})\s+\1\s*=\s*(.+)", h)
        if f:
            definitions[f[2]] = (name, f[1], f[3])
    for name, h in hyps.items():
        if "Nat.gcd" not in h or not re.search(rf"\b{x}\b", h):
            continue
        f = re.fullmatch(rf"∀\s*({ID})(?:\s*:\s*Nat)?\s*,\s*(.+)", h)
        if f and f[1] != x:
            for value in (0, 1):
                terms.append(re.sub(rf"\b{f[1]}\b", str(value), f[2]))
                proofs.append(f"({name} {value})")
        elif definitions:
            for func, (eq, arg, rhs) in definitions.items():
                if re.search(rf"\b{func}\b", h):
                    # Do not expand long chains of local functions into huge terms.
                    if len(h) > 512 or len(rhs) > 256 or h.count(func) > 8:
                        return
                    h = re.sub(
                        rf"\b{func}\s*(\([^()]+\)|{ID})",
                        lambda mm: "(" + re.sub(rf"\b{arg}\b", mm[1], rhs) + ")",
                        h,
                    )
                    steps.append(f"simp only [{eq}] at {name}")
            terms.append(h)
            proofs.append(name)
    if len(terms) < 2 or len(terms) > 14:
        return
    chain = " ∧ ".join(f"({t})" for t in terms)
    steps += [
        "apply Nat.le_of_not_lt",
        "intro hsmall",
        f"have ht : ∀ {x} : Nat, {x} < {limit} → ¬ ({chain}) := by set_option synthInstance.maxSize 512 in decide",
        f"exact ht {x} hsmall ⟨" + ", ".join(proofs) + "⟩",
    ]
    yield "\n".join(steps)


def square_witness(hyps, goal):
    for name, cond in hyps.items():
        m = re.fullmatch(r"Nat\.sqrt\s*(\([^()]+\))\s*\*\s*Nat\.sqrt\s*\1\s*=\s*(.+)", cond)
        if not m:
            continue
        for h, bound in hyps.items():
            b = re.fullmatch(rf"({ID})\s*<\s*{N}", bound)
            if not b or int(b[2]) > 32:
                continue
            x, k = b.groups()
            rhs = m[2]
            # Check the bound in Lean as part of the proof, even if the estimate is poor.
            size = re.fullmatch(rf"{N}\s*\*\s*{x}\s*\+\s*{N}", rhs)
            if not size:
                continue
            if not int(k):
                continue
            r = isqrt(int(size[1]) * (int(k) - 1) + int(size[2])) + 1
            if r * int(k) > 350:
                continue
            yield f"""let y := Nat.sqrt {m[1]}
have hy : y ^ 2 = {rhs} := by simpa only [Nat.pow_two] using {name}
have hb : y < {r} := (Nat.pow_lt_pow_iff_left (by decide : (2 : Nat) ≠ 0)).mp (by rw [hy]; omega)
have ht : ∀ {x} : Nat, {x} < {k} → ∀ j : Nat, j < {r} → j ^ 2 = {rhs} → ({goal}) := by decide
exact ht {x} {h} y hb hy"""


def suggest(ctx, goal):
    hyps = dict(bindings(ctx))
    if "%" in ctx and "%" in goal:
        from .residues import polynomial

        yield polynomial(hyps, goal)
    if not any(t in ("Nat", "ℕ") for t in hyps.values()):
        return
    if "Nat.gcd" in ctx + goal:
        yield from gcd_plans(hyps, goal)
        yield from finite_lower(hyps, goal)
    if "Nat.sqrt" in ctx:
        yield from square_witness(hyps, goal)
    if "^" in ctx:
        yield from powers(hyps, goal)
    for name, h in hyps.items():
        m = re.fullmatch(rf"({ID})\s*\*\s*({ID})\s*=\s*{N}", h)
        if m:
            yield factor_certificate(m[1], m[2], int(m[3]), goal, f"have hprod := {name}")

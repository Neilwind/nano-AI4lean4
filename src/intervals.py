"""Turn integer constraints into monotone bounds or small, checkable finite tables."""

from __future__ import annotations
import re

from .arithmetic import bindings, ID, N


def crossing(target, value):
    lo, hi = 0, 1
    while value(hi) < target:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if value(mid) < target:
            lo = mid + 1
        else:
            hi = mid
    return lo if value(lo) == target else None


def nat_product(hyps, target):
    # Product of two increasing affine factors.
    factor = rf"\(\s*({ID})\s*\+\s*{N}\s*\)"
    for h in hyps.values():
        m = re.fullmatch(rf"{factor}\s*\*\s*{factor}\s*=\s*{N}", h)
        if not m or m[1] != m[3] or hyps.get(m[1]) != "Nat":
            continue
        x, u, v = m[1], int(m[2]), int(m[4])
        r = crossing(int(m[5]), lambda i: (i + u) * (i + v))
        if r is None or x not in target:
            continue
        yield f"""by_cases hlo : {x} < {r}
· have := Nat.mul_le_mul (show {x}+{u} ≤ {r + u}-1 by omega) (show {x}+{v} ≤ {r + v}-1 by omega)
  omega
by_cases hhi : {r} < {x}
· have := Nat.mul_le_mul (show {r + u + 1} ≤ {x}+{u} by omega) (show {r + v + 1} ≤ {x}+{v} by omega)
  omega
omega"""


def shifted_product(hyps):
    # ab=p, (a+u)(b-v)=q implies an increasing affine relation between a and b.
    for eq, h in hyps.items():
        m = re.fullmatch(rf"({ID})\s*\*\s*({ID})\s*=\s*{N}", h)
        if not m:
            continue
        a, b, p = m.groups()
        if any(hyps.get(x) != "Nat" for x in (a, b)):
            continue
        for other, s in hyps.items():
            shift = re.fullmatch(
                rf"\(\s*{a}\s*\+\s*{N}\s*\)\s*\*\s*\(\s*{b}\s*-\s*{N}\s*\)\s*=\s*{N}", s
            )
            if not shift:
                continue
            u, v, q = map(int, shift.groups())
            if not all((u, v, q, int(p))):
                continue
            c = q - int(p) + u * v
            r = crossing(int(p) * u, lambda z: z * (v * z + c))
            if not r or (v * r + c) % u:
                continue
            t = (v * r + c) // u
            yield f"""rw [Nat.mul_sub, Nat.add_mul, {eq}, Nat.add_mul] at {other}
by_cases hi : {r + 1} ≤ {a}
· have := Nat.mul_le_mul hi (show {t + 1} ≤ {b} by omega)
  omega
by_cases lo : {a} ≤ {r - 1}
· have := Nat.mul_le_mul lo (show {b} ≤ {t - 1} by omega)
  omega
omega"""


def cubic(hyps):
    # Outside [-d,d], the sign or monotonicity determines the result. Check the middle by reduction.
    for name, h in hyps.items():
        m = re.fullmatch(
            rf"\(\s*({ID})\s*-\s*{N}\s*\)\s*\*\s*\1\s*\*\s*\(\s*\1\s*\+\s*\2\s*\)\s*=\s*{N}", h
        )
        if not m or hyps.get(m[1]) != "Int":
            continue
        x, d, n = m[1], int(m[2]), int(m[3])
        if not 0 < d <= 16 or n <= d**3:
            continue
        r = crossing(n, lambda z: (z - d) * z * (z + d))
        if not r:
            continue
        small = re.sub(rf"\b{x}\b", f"((i : Int) - {d})", h)
        yield f"""have hpos : {d} ≤ {x} := by
  apply Int.le_of_not_gt
  intro hbad
  by_cases hneg : {x} ≤ -{d}
  · have hh := Int.mul_nonneg_of_nonpos_of_nonpos (show {x} - {d} ≤ 0 by omega) (show {x} ≤ 0 by omega)
    have := Int.mul_nonpos_of_nonneg_of_nonpos hh (show {x} + {d} ≤ 0 by omega)
    omega
  have ht : ∀ i : Nat, i < {2 * d} → ¬ ({small}) := by decide
  apply ht ({x}+{d}).toNat (by omega)
  rw [show ((({x}+{d}).toNat : Int) - {d}) = {x} by omega]
  exact {name}
by_cases hlo : {x} ≤ {r - 1}
· have hm := Int.mul_le_mul (show {x} - {d} ≤ {r - 1 - d} by omega) hlo (by omega) (by decide)
  have := Int.mul_le_mul hm (show {x} + {d} ≤ {r - 1 + d} by omega) (by omega) (by decide)
  omega
by_cases hhi : {r + 1} ≤ {x}
· have hm := Int.mul_le_mul (show {r + 1 - d} ≤ {x} - {d} by omega) hhi (by decide) (by omega)
  have := Int.mul_le_mul hm (show {r + 1 + d} ≤ {x} + {d} by omega) (by decide) (Int.mul_nonneg (by omega) (by omega))
  omega
omega"""


def modulus(hyps, goal):
    # a*x ≡ b, x ≡ t mod m. Eliminate x before enumerating candidate moduli.
    for eq, h in hyps.items():
        first = re.fullmatch(rf"{N}\s*\*\s*({ID})\s*%\s*({ID})\s*=\s*{N}", h)
        if not first:
            continue
        a, x, m, b = first.groups()
        if hyps.get(m) != "Int" or hyps.get(x) != "Int":
            continue
        bound = re.search(rf"(\d{{1,3}})\s*≤\s*{m}\s*∧\s*{m}\s*≤\s*{N}", " ".join(hyps.values()))
        if not bound or m not in goal:
            continue
        lo, hi = map(int, bound.groups())
        if not 1 <= lo <= hi <= 200:
            continue
        for eq2, cond in hyps.items():
            second = re.fullmatch(
                rf"\(\s*{x}\s*-\s*{N}(?:\s*\^\s*([1-6]))?\s*\)\s*%\s*{m}\s*=\s*0", cond
            )
            if not second:
                continue
            t = int(second[1]) ** int(second[2] or 1)
            value = int(a) * t - int(b)
            if not 0 < value < 10**10:
                continue
            divisors = [k for k in range(lo, hi + 1) if value % k == 0]
            if len(divisors) != 1:
                continue
            expr = cond.split("%")[0].strip()
            yield f"""have hu := Int.emod_add_mul_ediv ({a}*{x}) {m}
have hv := Int.emod_add_mul_ediv {expr} {m}
rw [{eq}] at hu
rw [{eq2}] at hv
have hd : {m} ∣ ({value} : Int) := by
  refine ⟨({a}*{x})/{m} - {a}*({expr}/{m}), ?_⟩
  grind
have ht : ∀ i : Nat, i < {hi + 1} → {lo} ≤ i → i ∣ {value} → i = {divisors[0]} := by decide
have hd' : {m}.toNat ∣ {value} := by
  apply Int.natCast_dvd_natCast.mp
  rw [Int.toNat_of_nonneg (by omega)]
  exact hd
have := ht {m}.toNat (by omega) (by omega) hd'
omega"""


def suggest(ctx, goal):
    if "*" not in ctx or "=" not in ctx or len(ctx) > 1000:
        return
    hyps = dict(bindings(ctx))
    if "Nat" in hyps.values() and "+" in ctx:
        yield from nat_product(hyps, goal)
        if "-" in ctx:
            yield from shifted_product(hyps)
    if "Int" in hyps.values() and "-" in ctx:
        if "+" in ctx:
            yield from cubic(hyps)
        if "%" in ctx:
            yield from modulus(hyps, goal)

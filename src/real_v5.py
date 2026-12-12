"""Small real-inequality certificates with variable exponents and symmetric constraints."""

from fractions import Fraction as F
import re

from .real_v3 import _NAME, _BINDER, _relation, _root, _linarith


def _split(hyps):
    steps = []
    for h, expr in hyps:
        if 1 <= expr.count("∧") <= 3:
            names = ", ".join(f"hPart{len(steps)}_{j}" for j in range(expr.count("∧") + 1))
            steps.append(f"rcases {h} with ⟨{names}⟩")
    return steps


def _reciprocals(hyps, goal):
    """Three-term harmonic mean bound. The denominators need not be independent."""
    side = goal.replace(" ", "").split("≤")[-1] if "≤" in goal else goal.replace(" ", "").split("≥")[0]
    term = r"(\d{1,6})/(\([\w+\-*/]+\)|\w+)"
    m = re.fullmatch(r"\+".join([term] * 3), side)
    if not m or len(set(m.group(1, 3, 5))) != 1:
        return None
    a, b, c = m.group(2, 4, 6)
    terms = [
        f"mul_nonneg (show 0 ≤ {u} by positivity) (sq_nonneg ({v}-{w}))"
        for u, v, w in ((a, b, c), (b, c, a), (c, a, b))
    ]
    return "\n".join([*_split(hyps), "field_simp", _linarith(terms)])


def _powers(hyps, goal):
    """Induction uses monotonicity to get the rearrangement inequality for two terms."""
    m = re.fullmatch(
        rf"\(\(({_NAME})\+({_NAME})\)/2\)\^({_NAME})≤\(\1\^\3\+\2\^\3\)/2", goal.replace(" ", "")
    )
    if not m:
        return None
    a, b, n = m.groups()
    if (n, "Nat") not in hyps:
        return None
    remove = [h for h, expr in hyps if re.search(rf"\b{n}\b", expr)]
    steps = [
        *([f"clear {' '.join(remove)}"] if remove else []),
        *_split(hyps),
        f"have hPowA : 0 ≤ {a} := by linarith",
        f"have hPowB : 0 ≤ {b} := by linarith",
        f"induction {n} with",
        "| zero => norm_num",
        "| succ k ih =>",
        "  rw [pow_succ,pow_succ,pow_succ]",
        "  apply (mul_le_mul_of_nonneg_right ih (by positivity)).trans",
        f"  rcases le_total {a} {b} with h|h",
    ]
    for sign in ("hPowA", "hPowB"):
        steps.append(
            f"  · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ {sign} h k))]"
        )
    return "\n".join(steps)


def _nnreal(hyps, goal):
    """Eliminate a common square equal to a direct and inverse multiple."""
    target = re.fullmatch(rf"({_NAME})\s*=\s*(?:\d{{1,6}}\s*\*\s*)?NNReal.sqrt \d{{1,6}}", goal)
    if not target:
        return None
    x = target[1]
    factors = {}
    for h, expr in hyps:
        m = re.fullmatch(rf"\(?{x}\^2\)?=(\d{{1,6}})([*/])({_NAME})", expr.replace(" ", ""))
        if m:
            factors[m[2]] = (h, int(m[1]), m[3])
    if len(factors) != 2:
        return None
    h1, a, y = factors["*"]
    h2, b, z = factors["/"]
    if y != z or not a or not b:
        return None
    root = _root(F(b, a))
    if root is None:
        return None
    return "\n".join(
        [
            *_split(hyps),
            f"have hPos : 0 < {y} := by positivity",
            f"have hProd := (eq_div_iff hPos.ne').mp {h2}",
            f"rw [{h1}] at hProd",
            "have hReal := congrArg (fun t : NNReal => (t : Real)) hProd",
            "push_cast at hReal",
            f"have hRoot : {y} = {root} := by",
            "  apply NNReal.coe_injective",
            "  push_cast",
            "  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp",
            "  linarith only [hReal]",
            "apply (sq_eq_sq₀ (by positivity) (by positivity)).mp",
            f"rw [{h1},hRoot,mul_pow,NNReal.sq_sqrt]",
            "norm_num",
        ]
    )


def _ordered(hyps, goal):
    """Use the first two elementary symmetric polynomials to bound three order statistics."""
    total = pair = order = None
    for h, expr in hyps:
        m = re.fullmatch(rf"({_NAME})≤({_NAME})∧\2≤({_NAME})", expr.replace(" ", ""))
        if m:
            order = h
            a, b, c = m.groups()
    if not order or len({a, b, c}) != 3:
        return None
    names = [a, b, c]
    for h, expr in hyps:
        if expr.count("=") != 1:
            continue
        _, q = _relation(expr, names)
        if not q.get((), 0):
            continue
        terms = {m: v for m, v in q.items() if m}
        if len(set(terms.values())) != 1:
            continue
        value = -q[()] / next(iter(terms.values()))
        if set(terms) == {(v,) for v in names}:
            total, hs = value, h
        elif set(terms) == {tuple(sorted(k)) for k in ((a, b), (a, c), (b, c))}:
            pair, hp = value, h
    if total is None or pair is None:
        return None
    d = _root(total * total - 3 * pair)
    if not d:
        return None
    low, mid1, mid2, high = [(total + i * d) / 3 for i in (-2, -1, 1, 2)]
    if any(max(abs(k.numerator), k.denominator) > 10**6 for k in (low, mid1, mid2, high)):
        return None
    target = goal.split("∧")
    if not 1 <= len(target) <= 6:
        return None
    steps = [
        f"rcases {order} with ⟨hab,hbc⟩",
        "have hac := le_trans hab hbc",
        f"have hS := congrArg (fun t : Real => t^2) {hs}",
    ]
    for i, x in enumerate(names):
        steps.append(f"have hT{i} := congrArg (fun t : Real => {x}*t) {hs}")
    if len(target) > 1:
        steps.append("refine ⟨" + ",".join(["?_"] * len(target)) + "⟩")
    for part in target:
        op, q = _relation(part, names)
        if op not in ("≤", "≥"):
            return None
        m = [t for t in q if t]
        if len(m) != 1 or len(m[0]) != 1:
            return None
        x = m[0][0]
        i = names.index(x)
        lower = q[m[0]] > 0
        bound = -q.get((), 0) / q[m[0]]
        endpoint = (low, mid1, mid2)[i] if lower else (mid1, mid2, high)[i]
        if endpoint != bound:
            return None
        facts = [hp, f"hT{i}"]
        block = []
        if i == 1:
            facts += [
                "mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc)",
                f"sq_nonneg ({x}-({bound}))",
            ]
        elif (i == 0) == lower:
            y, z = (b, c) if i == 0 else (a, b)
            facts += ["hS", f"sq_nonneg ({y}-{z})", f"sq_nonneg ({x}-({bound}))"]
        else:
            rel = f"({mid1}) < {c}" if lower else f"{a} < ({mid2})"
            sign = "hbc" if lower else "hab"
            block = ["by_contra! hOutside", f"have hAcross : {rel} := by linarith only [hab,hbc,{hs}]"]
            facts += [
                f"mul_nonneg (sub_nonneg.mpr {sign}) (sub_nonneg.mpr hac)",
                "mul_pos (sub_pos.mpr hOutside) (sub_pos.mpr hAcross)",
            ]
        block.append(_linarith(facts))
        steps.append("· " + "\n  ".join(block) if len(target) > 1 else "\n".join(block))
    return "\n".join(steps)


def _cyclic(hyps, goal):
    """Tangent lower bound for a cyclic sum u/sqrt(u+v), scaled by the target."""
    m = re.match(r"(\d{1,4})/Real.sqrt(\d{1,4})≤", goal.replace(" ", ""))
    if not m:
        return None
    num, den = m.groups()
    q = F(int(num) ** 2, int(den))
    if not q:
        return None
    k = 4 * q * q / 27
    for h0, expr in hyps:
        pos = re.fullmatch(rf"0<({_NAME})∧0<({_NAME})∧0<({_NAME})", expr.replace(" ", ""))
        if pos:
            a, b, c = pos.groups()
            break
    else:
        return None
    cyclic = [(a, b), (b, c), (c, a)]
    if goal.replace(" ", "")[m.end() :] != "+".join(f"{u}/Real.sqrt({u}+{v})" for u, v in cyclic):
        return None
    for h, expr in hyps:
        if "≤" in expr or "≥" in expr:
            op, p = _relation(expr, [a, b, c])
            if p == {(): -k, **{tuple(sorted(z)): F(1) for z in cyclic}}:
                break
    else:
        return None
    s = f"({a}+{b}+{c})"
    return f"""rcases {h0} with ⟨hx,hy,hz⟩
let d : Real := {num}/Real.sqrt {den}
let r : Real := {s}/d
have dp : 0 < d := by unfold d; positivity
have rp : 0 < r := by unfold r; positivity
have ds : d^2 = {q} := by
  unfold d
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num
have tangent (u v : Real) (hu : 0 < u) (hv : 0 < v) :
    3*r^2*u - u*(u+v) ≤ 2*r^3*(u/Real.sqrt (u+v)) := by
  have ht := Real.sqrt_pos.mpr (add_pos hu hv)
  rw [← mul_div_assoc, le_div_iff₀ ht]
  have hq := Real.sq_sqrt (add_pos hu hv).le
  linarith only [mul_nonneg hu.le (mul_nonneg (sq_nonneg (r - Real.sqrt (u+v))) (show 0 ≤ 2*r+Real.sqrt (u+v) by positivity)), congrArg (fun t : Real => u*t*Real.sqrt (u+v)) hq]
have main : 0 ≤ r^2*{s} - {s}^2 + {k} := by
  unfold r
  rw [div_pow, ds]
  linarith only [mul_nonneg (sq_nonneg ({s} - 2*({q})/3)) (show 0 ≤ {s}+({q})/3 by positivity)]
have rd : r*d = {s} := div_mul_cancel₀ _ dp.ne'
apply (mul_le_mul_iff_right₀ (show 0 < 2*r^3 by positivity)).mp
change 2*r^3*d ≤ _
linarith only [tangent {a} {b} hx hy, tangent {b} {c} hy hz, tangent {c} {a} hz hx, main, {h}, congrArg (fun t : Real => r^2*t) rd]"""


def suggest(ctx: str, goal: str) -> list[str]:
    if len(ctx) + len(goal) > 1600 or not ("Real" in ctx or "ℝ" in ctx):
        return []
    hyps = _BINDER.findall(ctx.replace("ℝ", "Real").replace("ℕ", "Nat"))
    try:
        if "NNReal.sqrt" in goal:
            proof = _nnreal(hyps, goal)
        elif goal.count("Real.sqrt") == 4:
            proof = _cyclic(hyps, goal)
        elif goal.count("/") == 4 and ("≤" in goal or "≥" in goal):
            proof = _reciprocals(hyps, goal)
        elif goal.count("^") == 3 and "≤" in goal:
            proof = _powers(hyps, goal)
        elif "≤" in goal and "∧" in ctx and ctx.count("=") >= 2:
            proof = _ordered(hyps, goal)
        else:
            return []
    except (ValueError, SyntaxError, IndexError, ZeroDivisionError, RecursionError):
        return []
    return [proof] if proof and len(proof) < 3000 else []

"""Proof search. User text is a proposition, never an executable Lean file."""

from __future__ import annotations

import json
import math
import re
import time
from textwrap import indent
from itertools import islice

from .policy import LABELS, MODEL, Policy, decompose
from .linear import suggest
from .arithmetic import suggest as arithmetic
from .real_extra import suggest as real_suggestions
from .scheduling import Schedule
from . import intervals, witness, nt_v3, real_v3, construction, nt_v4, real_v4
from . import finite, nt_v5, real_v5
from .runtime import ROOT, Checker

IDENT = r"[^\W\d_][\w']*"
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|by|set_option|where|"
    r"macro|elab|run_elab|run_tac|native_decide|import|opaque|"
    r"example|theorem|lemma|def|instance|namespace|open|end|"
    r"partial|mutual|initialize|inductive|syntax|deriving)\b"
)
SAFE = re.compile(r"[\w\s.'():{}\[\],+*/^=<>%|!∣∤∧∨→↔¬∀∃↑↓≤≥≠ℕℤℚℝ⟨⟩∘⁻¹∈∉∑∏∩∪⊆∅∥•√×∤₀₁₂₃₄₅₆₇₈₉-]+")
DEFAULT_ORDER = (
    "simp",
    "omega",
    "decide",
    "grind",
    "rfl",
    "ac_rfl",
    "assumption",
    "apply",
    "rewrite",
    "split",
    "witness",
    "induction",
    *LABELS[12:],
)


def parse_statement(text, mathlib=False):
    if not isinstance(text, str) or not 0 < len(text) <= 4096:
        raise ValueError("请输入一条长度不超过 4096 字符的 Lean 命题。")
    s = re.sub(r":=\s*by\s*$", "", text.strip()).strip()
    if not mathlib:
        s = s.translate(str.maketrans({"ℕ": "Nat", "ℤ": "Int", "ℚ": "Rat"}))
        if re.search(r"ℝ|\bReal\b", s):
            raise ValueError("实数命题请启用 --mathlib。")
    match = re.match(rf"^(?:theorem|lemma)\s+({IDENT})(?=\s|[:({{])", s)
    if match:
        name = match[1]
        rest = s[match.end() :]
    elif re.match(r"^example\b", s):
        name, rest = "nano_goal", s[7:]
    else:
        name, rest = "nano_goal", " : " + s
    if (
        not SAFE.fullmatch(rest)
        or FORBIDDEN.search(rest)
        or FORBIDDEN.search(name)
        or any(t in rest for t in (":=", "--", "/-", "-/", "..", "=>"))
        or re.search(r"\b_\b", rest)
    ):
        raise ValueError("只接受一个数学命题，请移除证明、占位符、命令或注释。")
    # Keep Unicode identifiers, but normalize whitespace for Lean's layout parser.
    rest = " ".join(rest.split())
    if ":" not in rest or rest.endswith(":"):
        raise ValueError("命题缺少结论。")
    return name, "theorem " + name + " " + rest


def _bound_vars(ctx, typ):
    return [
        v
        for g in re.findall(r"[\({]([\w' ]+)\s*:\s*" + typ + r"\s*[\)}]", ctx)
        for v in g.split()
        if re.fullmatch(IDENT, v)
    ]


def extra_certificates(ctx, goal, mathlib, deadline=None, edition=5):
    intro = ""
    # Expose explicit universal binders to the same planners used for theorem arguments.
    while match := re.fullmatch(rf"∀\s+({IDENT}(?:\s+{IDENT})*)\s*:\s*(Nat|Int|Real)\s*,\s*(.+)", goal):
        xs, typ, goal = match.groups()
        if len(xs) > 120 or len(intro) > 160:
            return
        ctx += f" ({xs} : {typ})"
        intro += f"intro {xs}\n"
    if goal.startswith("∃"):
        for proof in witness.suggest(ctx, goal, deadline):
            yield "synthesis", intro + proof
    if mathlib and "Real" in ctx:
        for proof in real_v3.suggest(ctx, goal):
            yield "algebra", intro + proof
    if "Nat" in ctx or "Int" in ctx:
        for method in (intervals.suggest, nt_v3.suggest):
            for proof in method(ctx, goal):
                yield "number_theory", intro + proof
    if intro:
        for proof in arithmetic(ctx, goal):
            if proof:
                yield "arithmetic", intro + proof
    if edition >= 4:
        for proof in construction.suggest(ctx, goal):
            yield "construction", intro + proof
        if "Nat" in ctx or "Int" in ctx:
            for proof in nt_v4.suggest(ctx, goal):
                yield "number_theory", intro + proof
        if mathlib and "Real" in ctx:
            for proof in real_v4.suggest(ctx, goal):
                yield "algebra", intro + proof
    if edition >= 5 and mathlib:
        for method, label in (
            (finite.suggest, "finite"),
            (nt_v5.suggest, "number_theory"),
            (real_v5.suggest, "algebra"),
        ):
            for proof in method(ctx, goal):
                yield label, intro + proof


def candidates(s, order, neighbors, mathlib, *, fast=None, edition=5, deadline=None):
    """Interleave short proofs with compositions, spending the first round on diversity."""
    ctx, goal = decompose(s)
    variables = _bound_vars(ctx, r"(?:Nat|ℕ|Int|ℤ|Rat|ℚ|ℝ|Real)")
    naturals = _bound_vars(ctx, r"(?:Nat|ℕ)")
    hyps = re.findall(rf"\(({IDENT})\s*:\s*[^()]*?[=<>≤≥∣≠]", ctx)
    prefix = "intros\n" if goal.startswith("∀") or "→" in goal else ""
    optimized = fast is not None
    if optimized:
        real_field = mathlib and ("Real" in ctx or "Real" in goal)
        if mathlib:
            for proof in real_suggestions(ctx, goal):
                yield "real_certificate", proof
        for proof in arithmetic(ctx, goal):
            if proof:
                yield "arithmetic", proof
        if edition >= 3:
            yield from extra_certificates(ctx, goal, mathlib, deadline, edition)
    lazy = callable(neighbors)
    lookup = neighbors if lazy else None
    if lazy:
        neighbors = [f"@{i}@" for i in range(4)]
    if goal.startswith("∀"):
        variables.extend(re.findall(rf"\b{IDENT}\b", goal.split(":", 1)[0])[:4])
    plans = {
        "decide": ["decide"] if not ctx and not prefix else [],
        "omega": ["omega"],
        "grind": ["grind", "grind => ring"],
        "simp": ["simp_all" if ctx else "simp", "simp_all <;> omega", "simp_all <;> grind"],
        "rfl": ["rfl"],
        "ac_rfl": ["ac_rfl"] if "=" in goal else [],
        "assumption": ["assumption"] if ctx or prefix else [],
        "split": ["constructor <;> first | omega | grind | simp_all"]
        if any(c in goal for c in ("∧", "↔"))
        else [],
        "induction": [f"induction {v} <;> simp_all <;> grind" for v in naturals[:2]],
        "apply": [f"apply {n}" for n in neighbors],
        "rewrite": [f"rw [{v}]\nall_goals first | omega | grind | simp_all" for v in hyps[:2]]
        + [f"rw [{n}]" for n in neighbors],
        "witness": [],
    }
    if "∃" in goal or "∣" in goal:
        terms = [*variables[:4], "0", "1"]
        if len(variables) >= 2:
            a, b = variables[:2]
            terms.extend([f"{a} + {b}", f"{b} - {a}", f"{a} * {b}"])
        terms += [f"{a} + 1" for a in variables[:2]]
        if "∃" in goal:
            if "<" in goal or ">" in goal:
                terms = [f"{x} + 1" for x in variables[:2]] + terms
            else:
                terms = re.findall(r"\b[0-9]{1,5}\b", goal) + terms
        plans["witness"] = [f"refine ⟨{t}, ?_⟩\nfirst | rfl | omega | grind" for t in terms]
    if "gcd" in s or "lcm" in s:
        plans["simp"].append("simp_all [Nat.gcd_comm, Nat.lcm_comm]")
    if "%" in s and hyps and "Nat" in s and "Int" not in s:
        plans["rewrite"].append(
            "simp (config := { maxSteps := 60 }) only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, *]\nall_goals decide"
        )
    if mathlib:
        plans.update(
            ring=["ring"],
            linarith=["linarith"],
            nlinarith=["nlinarith"],
            norm_num=["norm_num", "norm_num at * <;> omega"],
            positivity=["positivity"],
            field_simp=["field_simp <;> ring"],
        )
        if not ctx and not prefix:
            order = ["norm_num", *(x for x in order if x != "norm_num")]
        elif "Real" in s or "ℝ" in s:
            field = {"ring", "nlinarith", "linarith", "field_simp", "positivity", "norm_num"}
            if "∧" in goal or "↔" in goal:
                plans["split"].insert(0, "constructor <;> first | linarith | nlinarith")
                field.add("split")
            if not any(x in goal for x in ("<", ">", "≤", "≥", "≠")):
                plans["positivity"] = []
            if re.search(r"/\s*(?:\(|[^\W\d_])", s):
                plans["field_simp"].insert(0, "field_simp at * <;> nlinarith")
            elif "/" not in s:
                plans["field_simp"] = []
            if "^" in s and any(x in goal for x in ("<", ">", "≤", "≥")):
                # A translated square gives nlinarith a certificate for quadratic bounds.
                for v in variables[:3]:
                    m = re.search(
                        rf"\b{re.escape(v)}\s*\^\s*2\s*([+-])\s*(\d+)\s*\*\s*{re.escape(v)}\b", s
                    )
                    if m:
                        square = f"sq_nonneg (2 * {v} {m[1]} {m[2]})"
                        plans["nlinarith"].insert(0, f"nlinarith [{square}]")
            if goal.startswith("Real.sqrt ") and "=" in goal:
                plans["nlinarith"].insert(
                    0, "apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr\nnlinarith"
                )
            if "^" in goal or re.search(r"\w+\s*[*/]\s*[^\W\d_]", goal):
                derived = suggest(ctx, goal)
                if derived:
                    plans["linarith"].insert(0, derived)
            if "∧" in goal:
                plans["nlinarith"] = ["constructor <;> " + t for t in plans["nlinarith"]]
            if "∧" in goal or "↔" in goal:
                plans["linarith"] = ["constructor <;> linarith"]
            # Penalize field solvers that cannot close goals with free variables alone.
            if ctx and "sqrt" not in s and any(x in ctx for x in ("=", "≤", "≥", "<", ">")):
                field.discard("norm_num")
                field.discard("ring")
            order = sorted(order, key=lambda x: x not in field)
        if any(x in ctx for x in ("<", "≤", ">", "≥")):
            plans["split"] += [f"interval_cases {x} <;> norm_num at *" for x in naturals[:1]]
    if optimized:
        if real_field:
            # The retrieval library covers Nat/Int/Rat. Avoid loading it for
            # real-only algebra. Local equalities can still be used directly.
            plans["apply"] = []
            plans["rewrite"] = [f"rw [{h}] <;> first | norm_num | ring" for h in hyps[:2]]
            if not naturals and "Int" not in ctx:
                plans["omega"] = []
                plans["simp"] = ["simp_all"]
                plans["ac_rfl"] = []
                plans["norm_num"] = ["norm_num at *"]
                plans["grind"] = ["grind"]
            if not any(x in goal for x in ("∧", "↔")):
                plans["split"] = []
            if "Real.sqrt" in goal and "=" in goal:
                plans["norm_num"].append("norm_num [Real.sqrt_sq_eq_abs]")
        if "∣" in goal:
            typ = "Int" if "Int" in ctx else "Nat"
            plans["apply"][:0] = [
                f"first | exact {typ}.dvd_mul_right _ _ | exact {typ}.dvd_mul_left _ _",
                f"apply {typ}.dvd_add <;> assumption",
            ]
        if "gcd" in goal:
            plans["apply"].insert(
                0,
                "first | exact Nat.gcd_dvd_left _ _ | exact Nat.gcd_dvd_right _ _ | apply Nat.dvd_gcd <;> assumption",
            )
        if mathlib and any(x in goal for x in "≤≥<>") and len(variables) >= 2:
            a, b = variables[:2]
            plans["nlinarith"].append(f"nlinarith [sq_nonneg ({a} - {b}), sq_nonneg ({a} + {b})]")
        # Apply measured priorities after restricting tactics to this domain.
        if not mathlib or real_field:
            if mathlib and not re.search(r"[=≠≤≥<>]", ctx) and "=" in goal and "sqrt" not in s:
                fast = ["ring", *fast] if ctx else ["norm_num", *fast]
            if goal.startswith("Real.sqrt "):
                fast = ["nlinarith", *fast]
            if "∀" in ctx and "rewrite" in order[:3]:
                fast = ["rewrite", *fast]
            if edition >= 4:
                if "Real.sqrt" in goal and "≠" in ctx and goal.count("Real.sqrt") >= 2:
                    fast = ["grind", *fast]
                if "∀" in ctx and "→ Nat" in ctx and "%" in goal:
                    fast = ["simp", *fast]
                elif "∣" in ctx and "%" in ctx and "≤" in goal:
                    fast = ["grind", *fast]
            order = list(dict.fromkeys([*fast, *order]))
        if edition >= 4 and mathlib and not prefix:
            # If a direct tactic was insufficient, try a short normalization/solver pair.
            if "|" in goal:
                plans["simp"].insert(
                    0, "simp only [abs_le, abs_lt, sq_abs] <;> constructor <;> linarith"
                )
            if "Real.sqrt" in goal + ctx:
                plans["nlinarith"].append(
                    "simp (disch := positivity) only [Real.sq_sqrt, Real.sqrt_sq_eq_abs, abs_of_nonneg] at * <;> nlinarith"
                )
            if "∣" in goal or "%" in goal or "Nat.Prime" in goal:
                plans["norm_num"].insert(0, "norm_num at * <;> grind")
            if not real_field and ctx and ("*" in s or "^" in s):
                plans["nlinarith"].append("ring_nf at * <;> first | omega | grind")
            if real_field and "^" in ctx:
                plans["grind"].append("ring_nf at * <;> grind")
            if real_field and any(op in goal for op in ("<", ">", "≤", "≥")) and "/" in goal:
                plans["field_simp"].append("field_simp <;> nlinarith")
    if not ctx and not prefix and not any(x in goal for x in ("∃", "∀", "→")):
        plans["apply"] = []
        plans["rewrite"] = []
    # Put the best lemma match first when its family is selected.
    seen = set()
    for level in range(max(map(len, plans.values()))):
        for label in order:
            options = plans.get(label, ())
            if level < len(options):
                tac = prefix + options[level]
                if lazy and "@" in tac:
                    if lookup is not None:
                        neighbors = lookup()
                        lookup = None
                    slot = int(tac.split("@")[1])
                    if slot >= len(neighbors):
                        continue
                    tac = tac.replace(f"@{slot}@", neighbors[slot])
                if tac not in seen:
                    seen.add(tac)
                    yield label, tac


class Prover:
    """A single serial session. Reuse start() across many statements."""

    def __init__(
        self,
        *,
        mathlib=False,
        model=MODEL,
        baseline=False,
        max_attempts=18,
        deadline=None,
        legacy=False,
        edition=5,
        core=False,
    ):
        self.mathlib = mathlib
        self.baseline = baseline
        self.max_attempts = max_attempts
        self.policy = Policy(model, deadline)
        self.legacy = legacy
        self.edition = 1 if legacy else edition
        self.schedule = Schedule(mathlib)
        if core and mathlib:
            raise ValueError("精简导入不能与 Mathlib 同时启用。")
        modules, paths = (["Init"] if core else ["Std"]), []
        if mathlib:
            config = ROOT / "vendor/mathlib.json"
            if not config.exists():
                raise RuntimeError("缺少离线 Mathlib 组件。请参阅 README。")
            cfg = json.loads(config.read_text(encoding="utf-8"))
            modules = cfg["modules"]
            paths = [ROOT / p for p in cfg["paths"]]
        self.header = "".join(f"import {m}\n" for m in modules) + "\nset_option autoImplicit false\n\n"
        self.checker = Checker(modules, paths)

    def start(self):
        self.checker.start()

    def close(self):
        self.checker.close()

    def plan(self, s, deadline=None, record=None):
        ranked = [] if self.baseline else self.policy.rank(s)
        order = DEFAULT_ORDER if self.baseline else [x for x, _ in ranked]
        fast = [] if self.baseline else self.schedule.proposals(s, ranked)
        if record is not None:
            record.update(ranking=list(order), priorities=fast, retrieved=False)

        def nearby():
            if record is not None:
                record["retrieved"] = True
            return self.policy.retrieve(s, deadline=deadline)

        return candidates(
            s,
            order,
            nearby,
            self.mathlib,
            fast=None if self.legacy else fast,
            edition=self.edition,
            deadline=deadline,
        )

    def prove(self, statement: str, timeout: float = 2.0):
        start = time.perf_counter()
        result = dict(
            status="failed",
            passed=False,
            attempts=0,
            code="",
            error="",
            tactic="",
            axioms=[],
            ranking=[],
            trace=[],
            label="",
        )
        if not math.isfinite(timeout) or timeout <= 0 or timeout > 3600:
            return dict(result, elapsed_ms=0, status="invalid", error="时限须大于 0 且不超过 3600 秒。")
        deadline = start + timeout
        try:
            name, s = parse_statement(statement, self.mathlib)
            for label, tactic in islice(self.plan(s, deadline, result), self.max_attempts):
                if time.perf_counter() >= deadline:
                    raise TimeoutError
                result["attempts"] += 1
                command = s + " := by\n" + indent(tactic, "  ") + "\n"
                before = time.perf_counter()
                checked = self.checker.check(name, command, deadline)
                result["trace"].append(
                    dict(
                        label=label,
                        tactic=tactic,
                        ok=checked["ok"],
                        ms=round(1000 * (time.perf_counter() - before), 3),
                    )
                )
                if checked["ok"]:
                    result.update(
                        status="proved",
                        passed=True,
                        code=self.header + command,
                        label=label,
                        tactic=tactic,
                        axioms=checked["axioms"],
                        error="",
                    )
                    break
                msg = checked["error"]
                if not result["error"]:
                    result["error"] = msg
                if (
                    any(
                        x in msg
                        for x in (
                            "unexpected token",
                            "unexpected identifier",
                            "theorem already exists",
                            "expected declaration",
                            "Unknown identifier",
                            "unknown identifier",
                            "unexpected end of input",
                        )
                    )
                    and result["attempts"] == 1
                ):
                    # A generated premise name can itself be unknown.
                    if label in ("omega", "grind", "simp", "rfl", "decide", "ac_rfl"):
                        result.update(status="invalid", error=msg)
                        break
        except TimeoutError:
            result["status"] = "timeout"
        except ValueError as exc:
            result.update(status="invalid", error=str(exc))
        except (RuntimeError, OSError) as exc:
            self.close()
            result.update(status="error", error=str(exc))
        end = time.perf_counter()
        if end >= deadline or result["status"] == "timeout":
            result.update(
                status="timeout",
                passed=False,
                error="已达单题时限，计为失败。",
                code="",
                tactic="",
                axioms=[],
                label="",
            )
            # Kill outstanding work. A stale reply must never validate the next theorem.
            self.checker.close(wait=False)
        result["elapsed_ms"] = round(1000 * (end - start), 3)
        return result

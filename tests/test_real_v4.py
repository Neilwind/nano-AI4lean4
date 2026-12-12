"""New algebra certificates must prove each variation and fail when sign conditions are removed."""

from textwrap import indent
import os
import time
import unittest

from src.real_v4 import suggest


VALID = [
    ("(u : Real) (k : 2 ≤ u)", "Real.sqrt (9*u^2-36*u+36) = 3*u-6"),
    ("(x y : Real) (k : x ≤ y)", "y - x = Real.sqrt (x^2+y^2-2*x*y)"),
    ("(a b d e : Real)", "(a*d+b*e)^2 ≤ (a^2+b^2)*(d^2+e^2)"),
    ("(i j k p q r : Real)", "(i*p+j*q+k*r)^2 ≤ (i^2+j^2+k^2)*(p^2+q^2+r^2)"),
    ("(u : Real) (h : 0 ≤ u) (g : u ≤ 1)", "0 ≤ u * (1 - u) * (u^2 + 1)"),
    ("(t : Real) (k : t≤2)", "3 ≤ 3 + (2 - t) * (t^2 + t + 1)"),
    ("(w : Real) (a : 0 ≤ w) (b : w≤1)", "0 ≤ w * (1-w)"),
    ("(x : Real) (a : -2 ≤ x) (b : x≤2)", "-2 ≤ x^3 - 3*x ∧ x^3 - 3*x ≤ 2"),
    ("(x y z : Real) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x+y+z=6)", "x*y*z ≤ 8"),
    ("(x y z : Real) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : 2*x+y+3*z=3)", "x*y*z ≤ 1/6"),
    ("(x y z : Real) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)", "27*x*y*z ≤ (x+y+z)^3"),
    ("(u v : Real) (a : 0<u) (b : 0<v) (h : u+v = 8)", "1 / (u+2) + 1 / (v+2) ≥ 1/3"),
    ("(s t : Real) (a : 0<s) (b : 0<t) (h : s+t=10)", "9/10 ≤ 4/s+1/t"),
    ("(x y z : Real) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x+y+z ≤ 1)", "x*y*z ≤ 1/27"),
    ("(x y : Real) (hx : 0 < x) (hy : 0 < y)", "4/(x+y) ≤ 1/x + 1/y"),
    ("(x y : Real) (hx : 0 < x) (hy : 0 < y)", "25/(x+y) ≤ 9/x + 4/y"),
]

MISSING_SIGNS = [
    ("(u : Real)", "Real.sqrt (u^2 - 2*u + 1) = 1-u"),
    ("(x y z : Real) (h : x+y+z=1)", "x*y*z ≤ 1/27"),
    ("(m n : Real)", "4/(m+n) ≤ 1/m + 1/n"),
]


class RealV4Tests(unittest.TestCase):
    def test_certificate_shapes(self):
        for ctx, goal in VALID:
            with self.subTest(goal=goal):
                (proof,) = suggest(ctx, goal)
                self.assertIn("linarith", proof)
                self.assertNotIn("sorry", proof)

    def test_bounds_and_mismatches(self):
        for ctx, goal in (
            ("(t : Real) (h : 0 ≤ t)", "t^3 - t ≥ 0"),
            ("(s : Real) (h : 2 ≤ s)", "Real.sqrt (s^2 - 4*s + 5) = s-2"),
            ("(p q r : Real) (h : p+q+r=1)", "p*q*r ≤ 1/28"),
            ("(p q r : Real) (h : p+q+r≥1)", "p*q*r ≤ 1/27"),
            ("(x y : Real) (a : 0<x) (b : 0<y)", "5/(x+y) ≤ 1/x + 1/y"),
            ("(t : Real)", "0 ≤ " + "(" * 16 + "5" + ")^4" * 16),
            ("(x : Int)", "0 ≤ x^2"),
        ):
            with self.subTest(goal=goal):
                self.assertEqual(suggest(ctx, goal), [])

    @unittest.skipUnless(os.getenv("NANO_TEST_MATHLIB") == "1", "optional Mathlib integration")
    def test_lean_certificates(self):
        from src.engine import Prover

        prover = Prover(mathlib=True)
        try:
            prover.start()
            for index, (ctx, goal) in enumerate(VALID + MISSING_SIGNS):
                with self.subTest(goal=goal):
                    name = f"real_extended_{index}"
                    (proof,) = suggest(ctx, goal)
                    command = f"theorem {name} {ctx} : {goal} := by\n" + indent(proof, "  ")
                    checked = prover.checker.check(name, command, time.perf_counter() + 12)
                    self.assertEqual(checked["ok"], index < len(VALID), checked)
        finally:
            prover.close()

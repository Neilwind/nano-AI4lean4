"""Regression tests for exact polynomial and root certificates, independent of benchmark IDs."""

import os
from textwrap import indent
import time
import unittest

from src.real_v3 import suggest


ROOTS = "(s t : Real) (hs : 0 ≤ s) (ht : 0 ≤ t) (ho : t ≤ s) (a : s + t = 13) (b : t * s = 36)"
DISTINCT = "(x y : Real) (h : y^2 = 3*y+4) (k : x^2=3*x+4) (l : y<x)"

VALID = [
    (ROOTS, "Real.sqrt s - Real.sqrt t = 1"),
    ("(a b c : Real) (h : a + b + c = 3)", "3 ≤ a^2 + b^2 + c^2"),
    ("(a b : Real)", "2 * a^2 * b^2 ≤ a^4 + b^4"),
    ("(a b : Real)", "a^3*b + b^3*a ≤ a^4+b^4"),
    ("(a b : Real)", "a^4 + 2*a^2*b^2 + b^4 ≥ 0"),
    ("(z : Real)", "z ^ 4 - 6*z^2 + 9 ≥ 0"),
    ("(x y : Real) (h : x+y=8)", "x*y ≤ 16"),
    ("(u v : Real) (a : u > 0) (b : 0 < v)", "2 ≤ u / v + v / u"),
    ("(m n : Real) (h : m^2+n^2=4)", "-26 ≤ 5*m+12*n ∧ 5*m+12*n ≤ 26"),
    ("(m n : Real) (a : m+n=14)", "10 ≤ m^2+n^2"),
    ("(x y : Real)", "x^2+2*y^2+2*x*y+6*y+9 ≥ 0"),
    ("(x₀ x₁ : Real)", "4*x₀ * x₁ ≤ (x₀+x₁)^2"),
    (DISTINCT, "x-y=5"),
    ("(m n : Real) (h : m*n=25) (a : m>0) (b : n>0)", "m+n ≥ 10"),
    (
        "(u v : Real) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : u + v = 17) (hb : v * u = 64)",
        "Real.sqrt u + Real.sqrt v = Real.sqrt 33",
    ),
    ("(z : Real) (h : z^2 - 2*z ≤ 15)", "-3 ≤ z ∧ z ≤ 5"),
    (ROOTS, "Real.sqrt t - Real.sqrt s = -1"),
    (
        "(a b : Real) (ha : 0 ≤ a) (hb : 0 ≤ b) (ho : a + b = 5) (hp : a*b=3)",
        "Real.sqrt a + Real.sqrt b = Real.sqrt (5+2*Real.sqrt 3)",
    ),
    ("(x y : Real) (h : x+2*y=3)", "x^2 - 2*x + y^2 + 4*y +5 ≥ 36 / 5"),
    ("(x y : Real) (h : x+2*y ≥ 3)", "x^2 - 2*x + y^2 + 4*y +5 ≥ 36 / 5"),
    ("(x y : Real) (h : x+y=3)", "x^2 + 2*y^2 ≥ 6"),
]

INVALID = [
    (ROOTS, "Real.sqrt s - Real.sqrt t = 2"),
    ("(m n : Real) (h : m*n=25)", "m+n ≥ 10"),
    (DISTINCT, "x-y=7"),
]


class RealV3Tests(unittest.TestCase):
    def test_suggestions(self):
        for ctx, goal in VALID:
            with self.subTest(goal=goal):
                (term,) = suggest(ctx, goal)
                self.assertIn("linarith", term)
                self.assertNotIn("sorry", term)
        (compact,) = suggest("(a b : Real)", "a^4 + 2*a^2*b^2 + b^4 ≥ 0")
        self.assertEqual(compact.count("sq_nonneg"), 1)

    def test_unsupported_and_resource_limits(self):
        for goal in (
            "0 < (x - y)^2",
            "x^4 + y^4 ≥ 3*x^2*y^2",
            "x + y ≥ 1",
            "1 / 0 ≤ x",
            "x^100 ≤ y^100",
            "x ^ 2 ≥ " + "(" * 11 + "3" + ") ^ 4" * 11,
            "x^2 ≥ " + "1" * 2000,
        ):
            with self.subTest(goal=goal):
                self.assertEqual(suggest("(x y : Real)", goal), [])
        self.assertEqual(suggest("(x y : Int)", "x^2 + y^2 ≥ 0"), [])

    @unittest.skipUnless(os.getenv("NANO_TEST_MATHLIB") == "1", "optional Mathlib integration")
    def test_mathlib_certificates_and_negative_controls(self):
        from src.engine import Prover

        prover = Prover(mathlib=True)
        try:
            prover.start()
            for i, (ctx, goal) in enumerate(VALID + INVALID):
                with self.subTest(goal=goal):
                    name = f"quadratic_rule_{i}"
                    (term,) = suggest(ctx, goal)
                    command = f"theorem {name} {ctx} : {goal} := by\n" + indent(term, "  ")
                    checked = prover.checker.check(name, command, time.perf_counter() + 12)
                    self.assertEqual(checked["ok"], i < len(VALID), checked)
        finally:
            prover.close()

"""Test bounded suggestion generation. Set NANO_TEST_MATHLIB=1 to recheck examples."""

import os
from textwrap import indent
import time
import unittest

from src.real_extra import suggest


EXTRA = (
    ("(x : Real) (hx : Real.sqrt (3 + Real.sqrt (x - 6)) + Real.sqrt (2 + x * 2) = 6)", "x = 7"),
    ("(x y : Real) (hx : x^4 * y^3 = 432) (hy : x / y^3 = 2 / 27)", "x + y = 5"),
    ("(x : Real) (hx : 7 = Real.sqrt (12 + Real.sqrt (x + 8)) + Real.sqrt (x + 1))", "x = 8"),
    ("(m n : Real) (a : n * m^3 = 128) (b : m^3 / n^2 = 16)", "m - n = 2"),
)


class RealExtraTests(unittest.TestCase):
    def test_monotone_radical(self):
        for i in (0, 2):
            (proof,) = suggest(*EXTRA[i])
            self.assertIn("Real.sqrt_lt_sqrt_iff_of_pos", proof)
            self.assertIn("lt_trichotomy", proof)

    def test_odd_powers(self):
        for i in (1, 3):
            (proof,) = suggest(*EXTRA[i])
            self.assertEqual(proof.count("Odd.pow_injective"), 2)
            self.assertNotIn("sorry", proof)

    def test_reject_nonunique_and_unsupported(self):
        for ctx in (
            "(x y : Real) (h : x^2 * y^2 = 36) (h2 : x / y = 2/3)",
            "(x y : Real) (h : x^2 * y^2 = 36) (h2 : x * y = 6)",
            "(x y : Real) (h : x^3 * y = 0) (h2 : x / y^2 = 0)",
            "(x y : Real) (h : x^3 * y = 2/0) (h2 : x / y^2 = 1)",
            "(x y : Nat) (h : x^2 * y = 4) (h2 : x / y = 2)",
            "(x : Real) (h : Real.sqrt (Real.sqrt x) + f x = 3)",
        ):
            self.assertEqual(suggest(ctx, "x = 2"), [])

    @unittest.skipUnless(os.getenv("NANO_TEST_MATHLIB") == "1", "optional Mathlib integration")
    def test_mathlib_certificates(self):
        from src.engine import Prover

        prover = Prover(mathlib=True)
        try:
            prover.start()
            for i, (ctx, goal) in enumerate(EXTRA):
                name = f"extra_case_{i}"
                (proof,) = suggest(ctx, goal)
                command = f"theorem {name} {ctx} : {goal} := by\n" + indent(proof, "  ")
                result = prover.checker.check(name, command, time.perf_counter() + 12)
                self.assertTrue(result["ok"], result)
        finally:
            prover.close()

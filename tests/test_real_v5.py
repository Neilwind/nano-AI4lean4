"""Check variable exponents, reciprocal sums, ordered equations and cyclic bounds."""

from textwrap import indent
import os
import time
import unittest

from src.real_v5 import suggest


VALID = [
    ("(u v : Real) (m : Nat) (hu : 0 ≤ u) (hv : 0 ≤ v)", "((u+v)/2)^m ≤ (u^m+v^m)/2"),
    ("(a b c : Real) (h : 0 < a ∧ 0 < b ∧ 0 < c)", "9/(a+b+c) ≤ 1/a+1/b+1/c"),
    ("(p q : NNReal) (hq : 0 < q) (a : p^2 = 5*q) (b : p^2 = 20/q)", "p = 1 * NNReal.sqrt 10"),
    (
        "(j k l : Real) (h : j ≤ k ∧ k ≤ l) (u : j+k+l = 6) (v : j*k+j*l+k*l=9)",
        "0 ≤ j ∧ j ≤ 1 ∧ 1 ≤ k ∧ k ≤ 3 ∧ 3 ≤ l ∧ l ≤ 4",
    ),
    ("(j k l : Real) (h : j ≤ k ∧ k ≤ l) (u : j+k+l = 6) (v : j*k+j*l+k*l=9)", "k ≤ 3"),
    (
        "(x y z : Real) (h : 0 < x ∧ 0 < y ∧ 0 < z) (k : 48 ≤ x*y+y*z+z*x)",
        "6/Real.sqrt 2 ≤ x/Real.sqrt (x+y) + y/Real.sqrt (y+z) + z/Real.sqrt (z+x)",
    ),
]


class RealV5Tests(unittest.TestCase):
    def test_variations(self):
        for ctx, goal in VALID:
            with self.subTest(goal=goal):
                (proof,) = suggest(ctx, goal)
                self.assertIn("linarith", proof)

    def test_unsupported(self):
        self.assertEqual(suggest(VALID[4][0], "k ≤ 2"), [])
        self.assertEqual(suggest(VALID[5][0].replace("48", "47"), VALID[5][1]), [])
        self.assertEqual(suggest(VALID[2][0].replace("20", "10"), VALID[2][1]), [])
        self.assertEqual(suggest(VALID[0][0].replace("Nat", "Real"), VALID[0][1]), [])

    @unittest.skipUnless(os.getenv("NANO_TEST_MATHLIB") == "1", "optional Mathlib integration")
    def test_lean_certificates(self):
        from src.engine import Prover

        prover = Prover(mathlib=True)
        try:
            prover.start()
            for index, (ctx, goal) in enumerate(VALID):
                with self.subTest(goal=goal):
                    name = f"real_ordered_{index}"
                    (proof,) = suggest(ctx, goal)
                    command = f"theorem {name} {ctx} : {goal} := by\n" + indent(proof, "  ")
                    checked = prover.checker.check(name, command, time.perf_counter() + 15)
                    self.assertTrue(checked["ok"], checked)
        finally:
            prover.close()

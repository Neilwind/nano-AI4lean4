"""Boundaries and independent Mathlib checks of the V5 number theory proposals."""

import os
from textwrap import indent
import time
import unittest

from src.engine import Prover
from src.nt_v5 import suggest

CASES = [
    ("(u v : Int)", "u^2 + v^2 ≠ 7"),
    ("(u v : Int)", "2*u^2 - 5*v^2 ≠ 1"),
    ("(p q : Nat) (h : p - q = 3) (hp : q * p = 40)", "p + q = 13"),
    ("(x : Nat) (h : ((x:Int)-3)^2 + ((x:Int)+3)^2 = 68)", "x*x = 25"),
    ("(k : Nat) (hp : Nat.Prime (2^k - 1))", "Nat.Prime k"),
    ("", "¬ (∀ u v : Int, (∃ i j, u = 3*i ∧ v = 3*j) ↔ (∃ t, u^2 + v^2 = 6*t))"),
]


class NumberTheoryV5(unittest.TestCase):
    def test_generator(self):
        for ctx, goal in CASES:
            self.assertEqual(len(list(suggest(ctx, goal))), 1, (ctx, goal))
        for ctx, goal in [
            ("(u v : Int)", "u^2 + v^2 ≠ 5"),
            ("(u v : Nat)", "u^2 - v^2 ≠ 0"),
            ("(m n : Nat) (hd : m - n = 1) (hm : m * n = 3)", "n = 1"),
            ("(x : Nat) (h : ((x:Int)-3)^2 = 1)", "x = 2"),
            ("(k : Nat) (hp : Nat.Prime (3^k - 1))", "Nat.Prime k"),
            ("", "¬ (∀ a b : Int, (∃ i j, a=2*i ∧ b=2*j) ↔ (∃ t, a^2 + b^2 = 4*t))"),
        ]:
            self.assertEqual(list(suggest(ctx, goal)), [], (ctx, goal))

    @unittest.skipUnless(os.getenv("NANO_TEST_MATHLIB") == "1", "Mathlib cold start optional")
    def test_lean(self):
        p = Prover(mathlib=True)
        try:
            p.start()
            for ctx, goal in CASES:
                with self.subTest(ctx=ctx, goal=goal):
                    (proof,) = suggest(ctx, goal)
                    code = f"theorem tc {ctx} : {goal} := by\n" + indent(proof, "  ") + "\n"
                    result = p.checker.check("tc", code, time.perf_counter() + 5)
                    self.assertTrue(result["ok"], (code, result))
        finally:
            p.close()

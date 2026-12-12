"""Tests of bounded number-theory certificates and their actual Std proofs."""

from textwrap import indent
import time
import unittest

from src.nt_v3 import suggest
from src.runtime import Checker


class NumberTheory(unittest.TestCase):
    def test_limits_and_counterexamples(self):
        for ctx, goal in [
            ("(m : Int)", "m ^ 4 % 5 = 0"),
            ("(n : Nat)", "n ^ 2 % 8 = 1"),
            ("(n : Nat) (h : n % 2 = 0)", "n ^ 2 % 8 = 1"),
            ("(n : Nat)", "Nat.gcd (2*n+1) (4*n+2) = 1"),
            ("(n : Nat)", "Nat.gcd (6*n+2) (4*n+2) = 2 + 1"),
            ("(a b : Nat) (h : b ∣ a)", "a ∣ b ^ 2"),
            ("(a b : Nat) (h : a ∣ b)", "a ∣ b ^ 0"),
            ("(n : Nat)", "(n - 1) ^ 2 % 3 = 0"),
            ("(n : Int)", "2 ∣ n ^ 5000 - n"),
            ("(n : Nat)", "2 ∣ n * (n+1) " + "+ n " * 80),
            ("(n : Nat)", "99 ∣ n ^ 2 - n"),
            ("(a b c : Nat)", "2 ∣ a * b * c * (a+b+c)"),
            ("(a b : Nat)", "2 ∣ a * (b/2)"),
            ("(x : Real)", "2 ∣ x ^ 2 - x"),
        ]:
            with self.subTest(ctx=ctx, goal=goal):
                self.assertEqual(list(suggest(ctx, goal)), [])

    def test_checked_certificates(self):
        checker = Checker()
        try:
            checker.start()
            for ctx, goal in [
                ("(k : Nat)", "Nat.gcd (3*k+1) (5*k+2) = 1"),
                ("(k : Nat)", "Nat.gcd (4*k+2) (6*k+4) = 2"),
                ("(k : Nat)", "Nat.gcd (7*k+2) (2*k+1) < 4"),
                ("(x y : Nat) (h : Nat.gcd x y = 5) (hs : 10 = x + y)", "x = y"),
                ("(a b c : Int) (h₁ : a ∣ b) (h₂ : b ∣ c)", "a ∣ b^2 - 7*c^4"),
                ("(a b c : Nat) (h₁ : a ∣ b) (h₂ : b ∣ c)", "a ∣ (b+2*a)^3 + (a*b-c^2)^4"),
                ("(k : Int)", "6 ∣ k ^ 3 - k"),
                ("(n : Nat)", "3 ∣ n ^ 3 - n"),
                ("(m : Int)", "m ^ 2 % 4 = 0 ∨ m ^ 2 % 4 = 1"),
                ("(k : Nat)", "(2*k+1)^2 % 8 = 1"),
                ("(y : Int) (hp : y % 2 = 1)", "y ^ 2 % 8 = 1"),
                ("(x : Nat) (h : 3 ∣ x)", "9 ∣ x ^ 2"),
                ("(m n : Int)", "2 ∣ n * m * (n + m)"),
                ("(a b : Nat) (ha : a % 2 = 0) (hb : 2 ∣ b)", "4 ∣ a * b"),
            ]:
                with self.subTest(ctx=ctx, goal=goal):
                    (proof,) = suggest(ctx, goal)
                    code = f"theorem nt_example {ctx} : {goal} := by\n" + indent(proof, "  ") + "\n"
                    result = checker.check("nt_example", code, time.perf_counter() + 4)
                    self.assertTrue(result["ok"], (result, code))
        finally:
            checker.close()

"""Kernel checks for Std polynomial, residue and induction certificates."""

from textwrap import indent
import time
import unittest

from src.nt_v4 import suggest
from src.runtime import Checker


class NumberTheoryV4(unittest.TestCase):
    def test_boundaries(self):
        for ctx, goal in [
            ("(m : Nat)", "Nat.gcd (m^2 + 2*m) (m + 2) = 1"),
            ("(n : Nat)", "Nat.gcd (n^2 + 3*n + 4) (n+1) = 1"),
            ("(n : Nat)", "Nat.gcd (n^30 + 1) n = 1"),
            ("(n : Nat)", "n^2 ≤ 2^n"),
            ("(n : Nat)", "n^200 ≤ 3^n"),
            ("(p q : Int) (h : p^2 + q^2 = 27)", "(p+q) % 3 = 0"),
            ("(a b : Nat) (h : Nat.gcd a b = 2) (d : a ∣ b^2)", "a = 1"),
        ]:
            with self.subTest(ctx=ctx, goal=goal):
                self.assertEqual(list(suggest(ctx, goal)), [])

    def test_kernel(self):
        p = Checker()
        try:
            p.start()
            for ctx, goal in [
                ("(n : Nat)", "Nat.gcd (n+2) (n^2 + 5*n+7) = 1"),
                ("(m : Nat)", "Nat.gcd (m^3 + 3*m^2 + 2*m + 4) (m+2) ≤ 4"),
                ("(p q : Nat) (h : Nat.Coprime p q) (d : q ∣ p^3)", "q=1"),
                ("(p q r : Nat) (h : Nat.gcd p q = 1) (d : q ∣ r*p)", "q ∣ r"),
                ("(x y : Nat) (h : Nat.lcm y x = x) (hd : 2*y < x) (hu : x ≤ 3*y)", "x=3*y"),
                ("(x y : Nat) (h : x^2 + y^2 = 19)", "(x+y)%2=1"),
                ("(x y : Int) (h : x^3 - y^3 = 18)", "3 ∣ x-y"),
                ("(x : Nat) (hx : 10 ≤ x)", "x^3 ≤ 2^x"),
                ("(x : Nat)", "x^2 ≤ 3^x"),
            ]:
                with self.subTest(ctx=ctx, goal=goal):
                    (proof,) = suggest(ctx, goal)
                    code = f"theorem nt_case {ctx} : {goal} := by\n" + indent(proof, "  ") + "\n"
                    response = p.check("nt_case", code, time.perf_counter() + 5)
                    self.assertTrue(response["ok"], (response, code))
        finally:
            p.close()

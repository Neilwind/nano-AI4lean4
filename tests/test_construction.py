"""Variations outside the development examples. Include a deliberately false nearby claim."""

import os
from pathlib import Path
import time
import unittest
from unittest.mock import patch

from src.engine import Prover
from src.policy import Policy, ROOT, rows
from src.evaluation import DATASETS, uses_mathlib
from src.witness import suggest


class LocalChecks(unittest.TestCase):
    def test_independent_splits(self):
        seen = set()
        for name in DATASETS:
            ids = [r["id"] for r in rows(ROOT / "data/benchmarks" / f"{name}.jsonl")]
            self.assertTrue(seen.isdisjoint(ids))
            self.assertEqual(len(ids), len(set(ids)))
            seen.update(ids)
        self.assertTrue(uses_mathlib("extended_real"))
        self.assertFalse(uses_mathlib("challenge_std"))

    def test_witness_limits(self):
        for proposition in [
            "∃ a : Nat, a ^ 99 = 27",
            "∃ a : Nat, a + 1 = 0",
            "∃ a : Real, ((((a / 2)^8)^8)^8)^8 = 7",
            "∃ a : Nat, foo(a) = 1",
        ]:
            self.assertFalse(list(suggest("", proposition)))
        with self.assertRaises(TimeoutError):
            list(suggest("", "∃ a b : Nat, a + b = 150", time.perf_counter() - 1))

    def test_index_and_fallback(self):
        indexed, raw = Policy(), Policy()
        query = "theorem n (x y : Nat) : Nat.gcd x y = Nat.gcd y x"
        with patch.object(indexed, "_build_index", side_effect=AssertionError("missed index")):
            first = indexed.retrieve(query)
        with patch("src.policy.INDEX", Path(__file__)):
            self.assertEqual(raw.retrieve(query), first)
        with self.assertRaises(ValueError):
            Prover(core=True, mathlib=True)

    def test_no_speculative_second_candidate(self):
        p = Prover(max_attempts=1)

        def plan(*args):
            yield "simp", "simp"
            raise AssertionError("generated an out-of-budget candidate")

        with (
            patch.object(p, "plan", plan),
            patch.object(p.checker, "check", return_value={"ok": False, "error": "rejected"}),
        ):
            r = p.prove("1 = 2", 1)
        self.assertFalse(r["passed"])
        self.assertEqual(r["attempts"], 1)


class KernelChecks(unittest.TestCase):
    def test_variants(self):
        p = Prover(core=True, max_attempts=1)
        try:
            p.start()
            for s in [
                "(n : Nat) (h : (n + 2) * (n + 6) = 45) : n = 3",
                "(a b : Nat) (h : a*b = 60) (g : (a+2)*(b-1)=60) : a = 10",
                "(i : Int) (h : (i - 2)*i*(i + 2) = 192) : i = 6",
                "(x m : Int) (h : 6 ≤ m ∧ m ≤ 10) (u : 3*x%m=1) (v : (x - 12)%m=0) : m=7",
                "(a b : Nat) (h : 3*a + 5*b = 13) (ha : 0 < a) (hb : 0 < b) : a*b = 2",
                "(a b : Nat) (h : a*b = 35) : a+b = 12 ∨ a+b = 36",
                "(n : Nat) (h : n*n ≤ 48) : n ≤ 6",
                ": ∀ n : Nat, ∃ k : Nat, n < k ∧ k ≤ n + 15 ∧ k % 3 = 2 ∧ k % 5 = 3",
                ": ∀ m : Int, ∃ t : Int, 4*t=12*m-8",
                ": ∃ i j : Nat, 5*i+13*j = 33 ∧ i > j",
                ": ∀ n : Nat, 3 ∣ n^3 - n",
            ]:
                with self.subTest(s=s):
                    r = p.prove("theorem example_v4 " + s, 4)
                    self.assertTrue(r["passed"], r)
                    self.assertEqual(r["attempts"], 1)
                    self.assertTrue(r["code"].startswith("import Init"))
            for s in [
                "(a b : Nat) (h : a*b = 35) : a+b = 11 ∨ a+b = 36",
                "(n : Nat) (h : (n + 2)*(n + 6) = 45) : n = 6",
                ": ∀ i : Nat, ∃ j : Nat, 2*j = 2*i + 1",
            ]:
                with self.subTest(s=s):
                    self.assertFalse(p.prove("theorem example_v4 " + s, 3)["passed"])
        finally:
            p.close()

    @unittest.skipUnless(os.getenv("NANO_TEST_MATHLIB") == "1", "optional Mathlib integration")
    def test_real_synthesis(self):
        p = Prover(mathlib=True)
        try:
            p.start()
            for s in [
                "∀ u : ℝ, ∃ v : ℝ, v ^ 2 - 8 * v + 16 = u ^ 2",
                "theorem mix (s t : ℝ) (h : s ≤ t) : ∃ m : ℝ, s ≤ m ∧ m ≤ t ∧ m-s=2*(t-m)",
                "theorem A (u : ℝ) (h : 0 ≤ u) : (Real.sqrt u)^2 = u",
                "theorem cast_a (k : Nat) (h : (k : Real) * (3:Real) = 18) : k = 6",
                "theorem on_range (a : ℝ) (h : ∑ k ∈ Finset.range 4, (a + k) = 26) : a = 5",
                "theorem small (T : Finset ℤ) (h : ∀ (n : ℤ), n ∈ T ↔ abs (n + 1) ≤ 2) : T.card = 5",
                "theorem coeffs (u v : ℤ) (h : ∀ z : ℝ, 6*z^2 - 4*z - 10 = (u*z - 5)*(v*z + 2)) : u*v+v = 8",
            ]:
                with self.subTest(s=s):
                    r = p.prove(s, 6)
                    self.assertTrue(r["passed"], r)
        finally:
            p.close()

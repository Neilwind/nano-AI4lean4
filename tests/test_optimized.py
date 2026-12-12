import time
import unittest
from unittest.mock import patch

from src.arithmetic import root_bound
from src.engine import Prover, parse_statement
from src.policy import COMPACT, MODEL, Policy, rows
from src.runtime import ROOT
from src.scheduling import family


class Optimized(unittest.TestCase):
    def test_model_does_not_block_on_index(self):
        p = Prover()
        self.assertIsNone(p.policy.index)
        with patch.object(p.policy, "retrieve", side_effect=AssertionError("speculative retrieval")):
            self.assertTrue(next(p.plan("theorem x : 34 % 7 = 6")))
        with self.assertRaises(TimeoutError):
            p.policy.retrieve("theorem a : True", deadline=time.perf_counter() - 1)
        self.assertIsNone(p.policy.index)

    def test_quantized_compatibility(self):
        p, q = Policy(MODEL), Policy(COMPACT)
        for s in (
            "theorem a : 1 = 1",
            "theorem x (n : Nat) : n + 5 ≥ n",
            "theorem f (x : Real) (h : 3*x = 12) : x = 4",
        ):
            self.assertEqual(p.rank(s)[0][0], q.rank(s)[0][0])
        self.assertEqual(p.library, q.library)

    def test_cost_data_uses_no_test_ids(self):
        for kind in ("real", "portable"):
            allowed = {r["id"] for r in rows(ROOT / f"data/benchmarks/{kind}_valid.jsonl")}
            if kind == "portable":
                allowed.update(r["id"] for r in rows(ROOT / "data/train/seed.jsonl"))
            data = list(rows(ROOT / f"models/{kind}_costs.jsonl"))
            ids = {r["id"] for r in data}
            self.assertEqual(len(ids), len(data))
            self.assertLessEqual(ids, allowed)
        self.assertEqual(family("theorem gcd_fake (x : Nat) : x = x", False), "linear")

    def test_real_planner_all_branches(self):
        p = Prover(mathlib=True)
        for row in rows(ROOT / "data/benchmarks/real_valid.jsonl"):
            _, s = parse_statement(row["statement"], True)
            self.assertTrue(list(p.plan(s)))
        self.assertIsNone(p.policy.index)

    def test_integer_roots(self):
        for d in range(2, 10):
            for n in (1, 2, 3, 7, 30, 71):
                self.assertEqual(root_bound(n**d, d), n)
                self.assertEqual(root_bound(n**d + 1, d), n + 1)


class Certificates(unittest.TestCase):
    def test_variants_and_false_targets(self):
        p = Prover(model=COMPACT, max_attempts=4)
        try:
            p.start()
            for s in [
                "theorem c (x : Nat) (a : Nat.gcd x 12 = 3) (b : Nat.lcm x 12 = 60) : x = 15",
                "theorem c (x : Nat) (a : x ^ 4 = 625) : x = 5",
                "theorem c (x : Nat) (a : 5 * x^2 + 3*x + 1 = 55) : x = 3",
                "theorem c (m n : Nat) (a : 1 < m) (b : 1 < n) (h : m * n = 35) : m + n = 12",
                "theorem c (u : Int) (h : u % 7 = 3) : (u + 2)^2 % 7 = 4",
                "theorem c (x : Nat) (a : 2 ≤ x) (b : ∃ u, u^2 = x) (c : ∃ v, v^5 = x) : 100 ≤ x",
                "theorem c (x : Nat) : Nat.gcd (x + 8) (3 * x + 5) ≤ 19",
            ]:
                with self.subTest(s=s):
                    r = p.prove(s, 4)
                    self.assertTrue(r["passed"], r)
                    self.assertEqual(r["label"], "arithmetic")
            for false in (
                "theorem c (x : Nat) (a : x ^ 4 = 625) : x = 7",
                "theorem c (m n : Nat) (h : m * n = 35) : m + n = 12",
                "theorem c (x : Nat) (a : Nat.gcd x 12 = 3) (b : Nat.lcm x 12 = 60) : x = 20",
            ):
                self.assertFalse(p.prove(false, 3)["passed"])
        finally:
            p.close()

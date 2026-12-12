import hashlib
import json
import time
import unittest

from src.engine import Prover, parse_statement
from src.evaluation import summary
from src.policy import Policy, MODEL, features, rows
from src.runtime import ROOT


class UnitTests(unittest.TestCase):
    def test_single_decl(self):
        self.assertEqual(parse_statement("example (n : ℕ) : n = n := by"),
                         ("nano_goal", "theorem nano_goal (n : Nat) : n = n"))
        self.assertEqual(parse_statement("∀ n : Nat, n ≤ n")[0], "nano_goal")
        self.assertEqual(parse_statement("lemma a : 2=2")[1], "theorem a : 2=2")
        for text in ["", "theorem demo : False := by sorry", "axiom a : False",
                     "False -- test", "by exact True.intro", "#eval 1", "import Std",
                     "True\ntheorem t : True", "theorem t : (by run_tac x)", "sorryAx",
                     "theorem b (x : _) : x = x", "True /-"]:
            with self.subTest(text=text), self.assertRaises(ValueError):
                parse_statement(text)

    def test_names_do_not_train(self):
        self.assertEqual(features("theorem abc (x : Nat) : x > 1"),
                         features("theorem xyz (n : Nat) : n > 1"))
        p = Policy()
        self.assertNotEqual(p.rank("theorem f : 52 % 7 = 3")[0][0],
                            p.rank("theorem f (n : Nat) (h : n = 8) : n + 1 = 9")[0][0])
        self.assertIn("Nat.gcd_comm", p.retrieve("theorem f (a b : Nat) : Nat.gcd a b = Nat.gcd b a"))

    def test_splits_and_weights(self):
        groups = []
        for subset in ("real_valid", "portable_valid", "real_test", "portable_test"):
            ds = list(rows(ROOT / f"data/benchmarks/{subset}.jsonl"))
            groups.append(set(r["id"] for r in ds))
            for r in ds:
                self.assertEqual(parse_statement(r["statement"], subset.startswith("real"))[0], r["id"])
        self.assertEqual(list(map(len, groups)), [20, 34, 30, 42])
        self.assertEqual(len(set.union(*groups)), 126)
        valid = groups[0] | groups[1]
        for name in ("feedback_real", "feedback_valid"):
            for r in rows(ROOT / f"data/train/{name}.jsonl"):
                self.assertIn(r["id"], valid)
        meta = json.loads(MODEL.read_text(encoding="utf-8"))["meta"]
        for name, digest in meta["training_sha256"].items():
            self.assertEqual(hashlib.sha256((ROOT / "data/train" / name).read_bytes()).hexdigest(), digest)

    def test_deadline_includes_late_results(self):
        p = Prover()
        def late(name, code, deadline):
            time.sleep(.03)
            return {"ok": True, "axioms": []}
        p.checker.check = late
        row = p.prove("1 = 1", .01)
        self.assertEqual(row["status"], "timeout")
        self.assertFalse(row["passed"])
        self.assertFalse(row["code"])
        self.assertEqual(summary([row])["accuracy"], 0)
        for timeout in (0, -1, float("nan"), float("inf")):
            self.assertEqual(p.prove("1 = 1", timeout)["status"], "invalid")


class LeanIntegration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.p = Prover(max_attempts=12)
        cls.p.start()

    @classmethod
    def tearDownClass(cls):
        cls.p.close()

    def test_actual_kernel(self):
        for stmt in (
            "theorem rem : 1234 % 7 = 2",
            "theorem rem (x y : Nat) : (x+y)^2=x^2+2*x*y+y^2",
            "∀ n : Nat, n + 5 > n",
            "theorem bounds (x y : Int) (h : x + 2 ≤ y) : x < y",
            "theorem gcdSwap (a b : Nat) : Nat.gcd a b = Nat.gcd b a",
            "theorem existsNat (a : Nat) : ∃ b : Nat, a < b",
        ):
            with self.subTest(stmt=stmt):
                r = self.p.prove(stmt, 5)
                self.assertTrue(r["passed"], r)
                self.assertIn(":= by", r["code"])
                self.assertNotIn("sorry", r["code"])
        self.assertFalse(self.p.prove("theorem rem : 1 = 2", 3)["passed"])

    def test_invalid_proof_does_not_pass(self):
        for code in ("theorem fx : False := by sorry",
                     "theorem fx : False := by admit",
                     "theorem fx : True := by trivial\ntheorem extra : True := by trivial",
                     "theorem fx : False := by decide"):
            with self.subTest(code=code):
                self.assertFalse(self.p.checker.check("fx", code, time.perf_counter()+3)["ok"])

    def test_timeout_recovery(self):
        pid = self.p.checker.process.pid
        r = self.p.prove("theorem a : 1 = 1", 1e-9)
        self.assertEqual(r["status"], "timeout")
        self.assertIsNone(self.p.checker.process)
        self.p.start()
        self.assertNotEqual(self.p.checker.process.pid, pid)
        self.assertTrue(self.p.prove("theorem a : 2 = 2", 3)["passed"])


if __name__ == "__main__":
    unittest.main()

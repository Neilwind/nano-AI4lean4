import unittest

from src.linear import suggest


class LinearTests(unittest.TestCase):
    def test_two_variables(self):
        ctx = "(x y : Real) (h₀ : x + y = 7) (h₁ : 3 * x + y = 45)"
        self.assertEqual(suggest(ctx, "x ^ 2 - y ^ 2 = 217"),
                         "have hv0 : x = 19 := by linarith\n"
                         "have hv1 : y = -12 := by linarith\n"
                         "norm_num [hv0, hv1]")
        self.assertIsNone(suggest(ctx, "x ^ 2 - y ^ 2 = 218"))

    def test_fractions_and_names(self):
        self.assertEqual(suggest("{u : ℝ} (hv0 : 3 * (u + 1) / 2 = 1)", "u ^ 2 = 1 / 9"),
                         "have hv1 : u = -1 / 3 := by linarith\nnorm_num [hv1]")

    def test_partial_solution_and_pivot_swap(self):
        ctx = "(a b c : Real) (h : b = 3) (g : a + b = 5)"
        self.assertEqual(suggest(ctx, "(a : Real) ^ 3 ≥ 8"),
                         "have hv0 : a = 2 := by linarith\nnorm_num [hv0]")
        self.assertIsNone(suggest(ctx, "a * c = 0"))

    def test_unsupported(self):
        for ctx in ["(x : Nat) (h : x = 1)", "(x : Real) (h : x * x = 1)",
                    "(x : ℝ) (h : x = 1) (g : x = 2)", "(x y : ℝ) (h : x + y = 1)",
                    "(x : ℝ) (h : x / 0 = 0)", "(x : ℝ) (h : x = 1",
                    "(x : ℝ) (h : x = 123456789123456789)",
                    "(x a b c d e f : Real) (h : x = 1)", "(x : ℝ) (h : x = f(1))"]:
            with self.subTest(ctx=ctx):
                self.assertIsNone(suggest(ctx, "x ^ 2 = 1"))

    def test_bounded_goal(self):
        for goal in ["x ^ 9000000 = 1", "x * = 1", "x = 1; anything", "x = 1" * 2000,
                     "(" * 20 + "x" + ")" * 20 + " = 1", "x = 1 / 0"]:
            self.assertIsNone(suggest("(x : Real) (h : x = 1)", goal))


if __name__ == "__main__":
    unittest.main()

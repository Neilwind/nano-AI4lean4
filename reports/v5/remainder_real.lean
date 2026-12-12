import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.PowMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.NatFactorial

set_option autoImplicit false

theorem mathd_algebra_188 (σ : Equiv ℝ ℝ) (h : σ.1 2 = σ.2 2) : σ.1 (σ.1 2) = 2 := by
  rw [h] <;> first | norm_num | ring
#print axioms mathd_algebra_188

theorem mathd_numbertheory_127 : (∑ k ∈ (Finset.range 101), 2^k) % 7 = 3 := by
  decide
#print axioms mathd_numbertheory_127

theorem mathd_algebra_314 (n : ℕ) (h₀ : n = 11) : (1 / 4)^(n + 1) * 2^(2 * n) = 1 / 4 := by
  norm_num
#print axioms mathd_algebra_314

theorem mathd_numbertheory_239 : (∑ k ∈ Finset.Icc 1 12, k) % 4 = 2 := by
  ac_rfl
#print axioms mathd_numbertheory_239

theorem algebra_sqineq_unitcircatbpamblt1 (a b: ℝ) (h₀ : a^2 + b^2 = 1) : a * b + (a - b) ≤ 1 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
#print axioms algebra_sqineq_unitcircatbpamblt1

theorem mathd_algebra_76 (f : ℤ → ℤ) (h₀ : ∀n, Odd n → f n = n^2) (h₁ : ∀ n, Even n → f n = n^2 - 4*n -1) : f 4 = -1 := by
  grind
#print axioms mathd_algebra_76

theorem mathd_algebra_346 (f g : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x - 3) (h₁ : ∀ x, g x = x + 1) : g (f 5 - 1) = 7 := by
  grind
#print axioms mathd_algebra_346

theorem mathd_numbertheory_3 : (∑ x ∈ Finset.range 10, ((x + 1)^2)) % 10 = 5 := by
  norm_num [Finset.sum_range_succ] at * <;> first | omega | linarith | grind
#print axioms mathd_numbertheory_3

theorem mathd_algebra_452 (a : ℕ → ℝ) (h₀ : ∀ n, a (n + 2) - a (n + 1) = a (n + 1) - a n) (h₁ : a 1 = 2 / 3) (h₂ : a 9 = 4 / 5) : a 5 = 11 / 15 := by
  grind
#print axioms mathd_algebra_452


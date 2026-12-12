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

theorem fresh_real_01 : ((7 : ℝ) / 9 - 5 / 12) / (11 / 4 + 1 / 2) = 1 / 9 := by
  norm_num at *
#print axioms fresh_real_01

theorem fresh_real_02 (x y : ℝ) (h₁ : 4 * x - y = 19) (h₂ : 2 * x + 3 * y = -1) : x ^ 3 - y ^ 3 = 91 := by
  grind
#print axioms fresh_real_02

theorem fresh_real_03 (x y z : ℝ) (h₁ : x + y = 5) (h₂ : y + z = 11) (h₃ : z + x = 8) : x * y * z = 28 := by
  grind
#print axioms fresh_real_03

theorem fresh_real_04 (x : ℝ) (h₁ : x ≠ -4) (h₂ : (3 * x - 1) / (x + 4) = 2) : x = 9 := by
  grind
#print axioms fresh_real_04

theorem fresh_real_05 (x y : ℝ) (hs : x + y = 6) (hp : x * y = 5) : x ^ 3 + y ^ 3 = 126 := by
  grind
#print axioms fresh_real_05

theorem fresh_real_06 (x y z : ℝ) : (x + y + z) ^ 3 - x ^ 3 - y ^ 3 - z ^ 3 = 3 * (x + y) * (y + z) * (z + x) := by
  ring
#print axioms fresh_real_06

theorem fresh_real_07 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : a * b = 9) : 6 ≤ a + b := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  linarith only [hp, sq_nonneg (a - b)]
#print axioms fresh_real_07

theorem fresh_real_08 (x y : ℝ) : (x + y) ^ 2 ≤ 5 * (x ^ 2 / 4 + y ^ 2) := by
  linarith only [sq_nonneg (x - 4 * y)]
#print axioms fresh_real_08

theorem fresh_real_09 (x : ℝ) (h : x ^ 2 + 4 * x = 12) (hx : x < 0) : x = -6 := by
  have hRoots0 : (x + 6) * (x - 2) = 0 := by linarith only [h]
  rcases mul_eq_zero.mp hRoots0 with hRoots0|hRoots0 <;> linarith only [hx, hRoots0]
#print axioms fresh_real_09

theorem fresh_real_10 (x : ℝ) (hx : 0 ≤ x) (h : Real.sqrt (x + 5) = x - 1) : x = 4 := by
  grind
#print axioms fresh_real_10

theorem fresh_real_11 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y = 10) (hp : x * y = 16) : Real.sqrt x + Real.sqrt y = 3 * Real.sqrt 2 := by
  have hprod : Real.sqrt x * Real.sqrt y = 4 := by
    rw [← Real.sqrt_mul (by positivity), hp]
    norm_num
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  linarith [Real.sq_sqrt (by positivity : (0:Real) ≤ x), Real.sq_sqrt (by positivity : (0:Real) ≤ y), Real.sq_sqrt (by positivity : (0:Real) ≤ 2)]
#print axioms fresh_real_11

theorem fresh_real_12 (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : -5 ≤ 3 * a + 4 * b ∧ 3 * a + 4 * b ≤ 5 := by
  constructor
  · linarith only [h, sq_nonneg (4 * a - 3 * b), sq_nonneg (3 * a + 4 * b + 5)]
  · linarith only [h, sq_nonneg (4 * a - 3 * b), sq_nonneg (-3 * a - 4 * b + 5)]
#print axioms fresh_real_12

theorem fresh_real_13 (a b c : ℝ) (h : a + b + c = 0) : 2 * (a ^ 4 + b ^ 4 + c ^ 4) = (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
  grind
#print axioms fresh_real_13

theorem fresh_real_14 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 4 ≤ (x / y + y / x) ^ 2 := by
  have hRatio : (x / y) * (y / x) = 1 := by field_simp
  linarith only [hRatio, sq_nonneg ((x / y) - (y / x))]
#print axioms fresh_real_14

theorem fresh_real_15 (x : ℝ) (h : x ^ 2 - 5 * x + 1 = 0) : x ^ 4 + 1 / x ^ 4 = 527 := by
  grind
#print axioms fresh_real_15

theorem fresh_real_16 : ∀ x : ℝ, ∃ y : ℝ, y ^ 2 + 6 * y + 10 = x ^ 2 + 1 := by
  intro x
  refine ⟨x - 3, ?_⟩
  first | ring | linarith | nlinarith
#print axioms fresh_real_16


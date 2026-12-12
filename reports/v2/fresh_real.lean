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
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
#print axioms fresh_real_07

theorem fresh_real_09 (x : ℝ) (h : x ^ 2 + 4 * x = 12) (hx : x < 0) : x = -6 := by
  nlinarith
#print axioms fresh_real_09

theorem fresh_real_10 (x : ℝ) (hx : 0 ≤ x) (h : Real.sqrt (x + 5) = x - 1) : x = 4 := by
  grind
#print axioms fresh_real_10

theorem fresh_real_13 (a b c : ℝ) (h : a + b + c = 0) : 2 * (a ^ 4 + b ^ 4 + c ^ 4) = (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
  grind
#print axioms fresh_real_13

theorem fresh_real_15 (x : ℝ) (h : x ^ 2 - 5 * x + 1 = 0) : x ^ 4 + 1 / x ^ 4 = 527 := by
  grind
#print axioms fresh_real_15


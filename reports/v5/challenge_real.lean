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

theorem challenge_real_01 : ((3 : ℝ) / 2 - 5 / 6) ^ 3 + (1 / 3) ^ 3 = 1 / 3 := by
  norm_num at *
#print axioms challenge_real_01

theorem challenge_real_02 (x y : ℝ) : (2 * x - 3 * y) ^ 2 + (3 * x + 2 * y) ^ 2 = 13 * (x ^ 2 + y ^ 2) := by
  ring
#print axioms challenge_real_02

theorem challenge_real_03 (u v w : ℝ) (h : u ≤ v) (k : v < w) : (u + 2 * v) / 3 < w := by
  grind
#print axioms challenge_real_03

theorem challenge_real_04 (x : ℝ) (h : (x - 7) / 4 = (x + 5) / 10) : x = 15 := by
  grind
#print axioms challenge_real_04

theorem challenge_real_05 (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) : (p / q - q / p) * (p * q) = p ^ 2 - q ^ 2 := by
  grind
#print axioms challenge_real_05

theorem challenge_real_06 (a b : ℝ) : 0 ≤ a ^ 2 * (b ^ 2 + 1) + b ^ 2 := by
  linarith only [sq_nonneg (a), sq_nonneg ((a * b)), sq_nonneg (b)]
#print axioms challenge_real_06

theorem challenge_real_07 : Real.sqrt (81 / 16) * Real.sqrt 4 = 9 / 2 := by
  nlinarith
#print axioms challenge_real_07

theorem challenge_real_08 (a b c : ℝ) (ha : a + b = 3) (hb : b + c = 8) (hc : c + a = 5) : a * b * c = 0 := by
  grind
#print axioms challenge_real_08

theorem challenge_real_09 (x y : ℝ) (h : x + y = 6) : x * y ≤ 9 := by
  linarith only [congrArg (fun t : Real => t ^ 2) h, sq_nonneg (x - y)]
#print axioms challenge_real_09

theorem challenge_real_10 (u v : ℝ) (hu : u - 2 * v = 1) (h : u * v = 6) : u = 4 ∨ u = -3 := by
  grind
#print axioms challenge_real_10

theorem challenge_real_11 (x y : ℝ) (hx : 2 < x) (hy : 1 < y) : x * y + 2 > x + 2 * y := by
  nlinarith
#print axioms challenge_real_11

theorem challenge_real_12 (u v : ℝ) (h : u ^ 2 + v ^ 2 = 17) (k : u * v = 4) : (u ^ 2 - v ^ 2) ^ 2 = 225 := by
  grind
#print axioms challenge_real_12

theorem challenge_real_13 (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  linarith only [sq_nonneg (2 * a - b - c), sq_nonneg (b - c)]
#print axioms challenge_real_13

theorem challenge_real_14 (x : ℝ) : (x - 3) ^ 2 + (x + 1) ^ 2 ≥ 8 := by
  linarith only [sq_nonneg (x - 1)]
#print axioms challenge_real_14

theorem challenge_real_15 (x y : ℝ) (h : x * y = 5) (k : 1 / x + 1 / y = 2) : x + y = 10 := by
  grind
#print axioms challenge_real_15

theorem challenge_real_16 (z : ℝ) (h : z ≤ 3) : Real.sqrt (z ^ 2 - 6 * z + 9) = 3 - z := by
  rw [show ((z ^ 2 - 6 * z + 9) : Real) = (3 - z) ^ 2 by ring, Real.sqrt_sq (by linarith)]
#print axioms challenge_real_16

theorem challenge_real_17 (a b c : ℝ) (h : a + b + c = 0) : a ^ 3 + b ^ 3 + c ^ 3 = 3 * a * b * c := by
  grind
#print axioms challenge_real_17

theorem challenge_real_18 (p q r s : ℝ) : (p * s - q * r) ^ 2 ≤ (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) := by
  linarith only [sq_nonneg ((p * r) + (q * s))]
#print axioms challenge_real_18

theorem challenge_real_19 (x : ℝ) (hx : 0 ≤ x) (h : Real.sqrt (x + 5) = x - 1) : x = 4 := by
  grind
#print axioms challenge_real_19

theorem challenge_real_20 (x y : ℝ) (h : x ≤ y) : ∃ z : ℝ, x ≤ z ∧ z ≤ y ∧ z - x = y - z := by
  refine ⟨(x + y) / 2, ?_, ?_, ?_⟩
  all_goals linarith
#print axioms challenge_real_20

theorem challenge_real_21 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 * b ^ 3 = 32) (k : a * b ^ 2 = 8) : a - b = 0 := by
  have hnz0 : a ≠ 0 := by intro hz; norm_num [hz] at h
  have hnz1 : b ≠ 0 := by intro hz; norm_num [hz] at h
  have hval0 : a = 2 := by
    apply Odd.pow_injective (show Odd (1 : Nat) from ⟨0, rfl⟩)
    calc a ^ 1 = (a ^ 2 * b ^ 3) ^ 2 / (a * b ^ 2) ^ 3 := by field_simp <;> ring
         _ = (2 : ℝ) ^ 1 := by rw [h, k]; norm_num
  have hval1 : b = 2 := by
    apply Odd.pow_injective (show Odd (1 : Nat) from ⟨0, rfl⟩)
    calc b ^ 1 = (a * b ^ 2) ^ 2 / (a ^ 2 * b ^ 3) := by field_simp <;> ring
         _ = (2 : ℝ) ^ 1 := by rw [h, k]; norm_num
  norm_num [hval0, hval1]
#print axioms challenge_real_21

theorem challenge_real_22 (t : ℝ) (h : -1 ≤ t) (k : t ≤ 1) : -1 ≤ 4 * t ^ 3 - 3 * t ∧ 4 * t ^ 3 - 3 * t ≤ 1 := by
  constructor
  · linarith only [(sub_nonneg.mpr h), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (2 * t - 1))]
  · linarith only [(sub_nonneg.mpr k), mul_nonneg (sub_nonneg.mpr k) (sq_nonneg (2 * t + 1))]
#print axioms challenge_real_22

theorem challenge_real_23 (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (h : u + v + w = 1) : u * v * w ≤ 1 / 27 := by
  have hLo := mul_nonneg (show 0 ≤ w by linarith) (sq_nonneg (u-v))
  have hHi := mul_nonneg (show 0 ≤ 4*((u+v+w)/3)-w by linarith) (sq_nonneg (w-((u+v+w)/3)))
  have hSum : u+v+w = 1 := by linarith only [h]
  linarith only [hLo, hHi, congrArg (fun t : Real => t ^ 3) hSum]
#print axioms challenge_real_23

theorem challenge_real_24 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : x + y = 5) : 1 / (x + 1) + 1 / (y + 1) ≥ 4 / 7 := by
  field_simp
  rw [show x = (5) + (-1) * y by linarith only [h]]
  linarith only [sq_nonneg (2 * y - 5)]
#print axioms challenge_real_24


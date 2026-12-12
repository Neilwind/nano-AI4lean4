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

theorem mathd_algebra_107 (x y : ℝ) (h₀ : x^2 + 8 * x + y^2 - 6 * y = 0) : (x + 4)^2 + (y-3)^2 = 5^2 := by
  grind
#print axioms mathd_algebra_107

theorem mathd_algebra_113 (x : ℝ) : x^2 - 14 * x + 3 ≥ 7^2 - 14 * 7 + 3 := by
  nlinarith [sq_nonneg (2 * x - 14)]
#print axioms mathd_algebra_113

theorem mathd_algebra_141 (a b : ℝ) (h₁ : (a * b)=180) (h₂ : 2 * (a + b)=54) : (a^2 + b^2) = 369 := by
  grind
#print axioms mathd_algebra_141

theorem mathd_algebra_142 (m b : ℝ) (h₀ : m * 7 + b = -1) (h₁ : m * (-1) + b = 7) : m + b = 5 := by
  grind
#print axioms mathd_algebra_142

theorem mathd_algebra_160 (n x : ℝ) (h₀ : n + x = 97) (h₁ : n + 5 * x = 265) : n + 2 * x = 139 := by
  grind
#print axioms mathd_algebra_160

theorem mathd_algebra_17 (a : ℝ) (h₀ : Real.sqrt (4 + Real.sqrt (16 + 16 * a)) + Real.sqrt (1 + Real.sqrt (1 + a)) = 6) : a = 8 := by
  have heval : Real.sqrt (4 + Real.sqrt (16 + 16 * (8))) + Real.sqrt (1 + Real.sqrt (1 + (8))) = (6 : ℝ) := by norm_num
  rcases lt_trichotomy a (8 : ℝ) with hlt | heq | hgt
  · have hcomp : (Real.sqrt (4 + Real.sqrt (16 + 16 * a)) + Real.sqrt (1 + Real.sqrt (1 + a)) : ℝ) < Real.sqrt (4 + Real.sqrt (16 + 16 * (8))) + Real.sqrt (1 + Real.sqrt (1 + (8))) :=
      (add_lt_add ((Real.sqrt_lt_sqrt_iff_of_pos (by norm_num)).mpr (add_lt_add_of_le_of_lt (le_refl _) ((Real.sqrt_lt_sqrt_iff_of_pos (by norm_num)).mpr (add_lt_add_of_le_of_lt (le_refl _) (by first | (gcongr <;> assumption) | linarith))))) ((Real.sqrt_lt_sqrt_iff_of_pos (by norm_num)).mpr (add_lt_add_of_le_of_lt (le_refl _) ((Real.sqrt_lt_sqrt_iff_of_pos (by norm_num)).mpr (add_lt_add_of_le_of_lt (le_refl _) hlt)))))
    exact False.elim ((ne_of_lt hcomp) (h₀.trans heval.symm))
  · exact heq
  · have hcomp : (Real.sqrt (4 + Real.sqrt (16 + 16 * (8))) + Real.sqrt (1 + Real.sqrt (1 + (8))) : ℝ) < Real.sqrt (4 + Real.sqrt (16 + 16 * a)) + Real.sqrt (1 + Real.sqrt (1 + a)) :=
      (add_lt_add ((Real.sqrt_lt_sqrt_iff (by norm_num)).mpr (add_lt_add_of_le_of_lt (le_refl _) ((Real.sqrt_lt_sqrt_iff (by norm_num)).mpr (add_lt_add_of_le_of_lt (le_refl _) (by first | (gcongr <;> assumption) | linarith))))) ((Real.sqrt_lt_sqrt_iff (by norm_num)).mpr (add_lt_add_of_le_of_lt (le_refl _) ((Real.sqrt_lt_sqrt_iff (by norm_num)).mpr (add_lt_add_of_le_of_lt (le_refl _) hgt)))))
    exact False.elim ((ne_of_lt hcomp) (heval.trans h₀.symm))
#print axioms mathd_algebra_17

theorem mathd_algebra_176 (x : ℝ) : (x + 1)^2 * x = x^3 + 2 * x^2 + x := by
  ring
#print axioms mathd_algebra_176

theorem mathd_algebra_24 (x : ℝ) (h₀ : x / 50 = 40) : x = 2000 := by
  grind
#print axioms mathd_algebra_24

theorem mathd_algebra_263 (y : ℝ) (h₀ : 0 ≤ 19 + 3 * y) (h₁ : Real.sqrt (19 + 3 * y) = 7) : y = 10 := by
  grind
#print axioms mathd_algebra_263

theorem mathd_algebra_329 (x y : ℝ) (h₀ : 3 * y = x) (h₁ : 2 * x + 5 * y = 11) : x + y = 4 := by
  grind
#print axioms mathd_algebra_329

theorem mathd_algebra_33 (x y z : ℝ) (h₀ : x ≠ 0) (h₁ : 2 * x = 5 * y) (h₂ : 7 * y = 10 * z) : z / x = 7 / 25 := by
  grind
#print axioms mathd_algebra_33

theorem mathd_algebra_332 (x y : ℝ) (h₀ : (x + y) / 2 = 7) (h₁ : Real.sqrt (x * y) = Real.sqrt 19) : x^2 + y^2 = 158 := by
  grind
#print axioms mathd_algebra_332

theorem mathd_algebra_338 (a b c : ℝ) (h₀ : 3 * a + b + c = -3) (h₁ : a + 3 * b + c = 9) (h₂ : a + b + 3 * c = 19) : a * b * c = -56 := by
  grind
#print axioms mathd_algebra_338

theorem mathd_algebra_354 (a d : ℝ) (h₀ : a + 6 * d = 30) (h₁ : a + 10 * d = 60) : a + 20 * d = 135 := by
  grind
#print axioms mathd_algebra_354

theorem mathd_algebra_359 (y : ℝ) (h₀ : y + 6 + y = 2 * 12) : y = 9 := by
  grind
#print axioms mathd_algebra_359

theorem mathd_algebra_362 (a b : ℝ) (h₀ : a^2 * b^3 = 32 / 27) (h₁ : a / b^3 = 27 / 4) : a + b = 8 / 3 := by
  have hnz0 : a ≠ 0 := by intro hz; norm_num [hz] at h₀
  have hnz1 : b ≠ 0 := by intro hz; norm_num [hz] at h₀
  have hval0 : a = 2 := by
    apply Odd.pow_injective (show Odd (3 : Nat) from ⟨1, rfl⟩)
    calc a ^ 3 = (a^2 * b^3) * (a / b^3) := by field_simp <;> ring
         _ = (2 : ℝ) ^ 3 := by rw [h₀, h₁]; norm_num
  have hval1 : b = 2 / 3 := by
    apply Odd.pow_injective (show Odd (9 : Nat) from ⟨4, rfl⟩)
    calc b ^ 9 = (a^2 * b^3) / (a / b^3) ^ 2 := by field_simp <;> ring
         _ = (2 / 3 : ℝ) ^ 9 := by rw [h₀, h₁]; norm_num
  norm_num [hval0, hval1]
#print axioms mathd_algebra_362

theorem mathd_algebra_388 (x y z : ℝ) (h₀ : 3 * x + 4 * y - 12 * z = 10) (h₁ : -2 * x - 3 * y + 9 * z = -4) : x = 14 := by
  grind
#print axioms mathd_algebra_388

theorem mathd_algebra_398 (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) (h₁ : 9 * b = 20 * c) (h₂ : 7 * a = 4 * b) : 63 * a = 80 * c := by
  grind
#print axioms mathd_algebra_398

theorem mathd_algebra_400 (x : ℝ) (h₀ : 5 + 500 / 100 * 10 = 110 / 100 * x) : x = 50 := by
  grind
#print axioms mathd_algebra_400

theorem mathd_algebra_412 (x y : ℝ) (h₀ : x + y = 25) (h₁ : x - y = 11) : x = 18 := by
  grind
#print axioms mathd_algebra_412

theorem mathd_algebra_419 (a b : ℝ) (h₀ : a = -1) (h₁ : b = 5) : -a - b^2 + 3 * (a * b) = -39 := by
  grind
#print axioms mathd_algebra_419

theorem mathd_algebra_427 (x y z : ℝ) (h₀ : 3 * x + y = 17) (h₁ : 5 * y + z = 14) (h₂ : 3 * x + 5 * z = 41) : x + y + z = 12 := by
  grind
#print axioms mathd_algebra_427

theorem mathd_algebra_432 (x : ℝ) : (x + 3) * (2 * x - 6) = 2 * x^2 - 18 := by
  ring
#print axioms mathd_algebra_432

theorem mathd_algebra_44 (s t : ℝ) (h₀ : s = 9 - 2 * t) (h₁ : t = 3 * s + 1) : s = 1 ∧ t = 4 := by
  grind
#print axioms mathd_algebra_44

theorem mathd_algebra_440 (x : ℝ) (h₀ : 3 / 2 / 3 = x / 10) : x = 5 := by
  grind
#print axioms mathd_algebra_440

theorem mathd_algebra_441 (x : ℝ) (h₀ : x ≠ 0) : 12 / (x * x) * (x^4 / (14 * x)) * (35 / (3 * x)) = 10 := by
  grind
#print axioms mathd_algebra_441

theorem mathd_algebra_478 (b h v : ℝ) (h₀ : 0 < b ∧ 0 < h ∧ 0 < v) (h₁ : v = 1 / 3 * (b * h)) (h₂ : b = 30) (h₃ : h = 13 / 2) : v = 65 := by
  grind
#print axioms mathd_algebra_478

theorem mathd_algebra_487 (a b c d : ℝ) (h₀ : b = a^2) (h₁ : a + b = 1) (h₂ : d = c^2) (h₃ : c + d = 1) (h₄ : a ≠ c) : Real.sqrt ((a - c)^2 + (b - d)^2)= Real.sqrt 10 := by
  grind
#print axioms mathd_algebra_487

theorem mathd_algebra_513 (a b : ℝ) (h₀ : 3 * a + 2 * b = 5) (h₁ : a + b = 2) : a = 1 ∧ b = 1 := by
  grind
#print axioms mathd_algebra_513

theorem mathd_algebra_80 (x : ℝ) (h₀ : x ≠ -1) (h₁ : (x - 9) / (x + 1) = 2) : x = -11 := by
  grind
#print axioms mathd_algebra_80


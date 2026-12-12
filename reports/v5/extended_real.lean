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

theorem mathd_algebra_158 (a : ℕ) (h₀ : Even a) (h₁ : ∑ k ∈ Finset.range 8, (2 * k + 1) - ∑ k ∈ Finset.range 5, (a + 2 * k) = (4:ℤ)) : a = 8 := by
  norm_num [Finset.sum_range_succ] at * <;> first | omega | linarith | grind
#print axioms mathd_algebra_158

theorem mathd_algebra_148 (c : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = c * x^3 - 9 * x + 3) (h₁ : f 2 = 9) : c = 3 := by
  grind
#print axioms mathd_algebra_148

theorem mathd_algebra_342 (a d: ℝ) (h₀ : ∑ k ∈ (Finset.range 5), (a + k * d) = 70) (h₁ : ∑ k ∈ (Finset.range 10), (a + k * d) = 210) : a = 42/5 := by
  norm_num [Finset.sum_range_succ] at * <;> first | omega | linarith | grind
#print axioms mathd_algebra_342

theorem algebra_apbon2pownleqapownpbpowon2 (a b : ℝ) (n : ℕ) (h₀ : 0 < a ∧ 0 < b) (h₁ : 0 < n) : ((a + b) / 2)^n ≤ (a^n + b^n) / 2 := by
  clear h₁
  rcases h₀ with ⟨hPart0_0, hPart0_1⟩
  have hPowA : 0 ≤ a := by linarith
  have hPowB : 0 ≤ b := by linarith
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ,pow_succ,pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (by positivity)).trans
    rcases le_total a b with h|h
    · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hPowA h k))]
    · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hPowB h k))]
#print axioms algebra_apbon2pownleqapownpbpowon2

theorem mathd_algebra_392 (n : ℕ) (h₀ : Even n) (h₁ : ((n:ℤ) - 2)^2 + (n:ℤ)^2 + ((n:ℤ) + 2)^2 = 12296) : ((n - 2) * n * (n + 2)) / 8 = 32736 := by
  have hi : (n : ℤ) = 64 := by nlinarith [Int.natCast_nonneg n]
  have hx : n = 64 := by omega
  rw [hx] <;> decide
#print axioms mathd_algebra_392

theorem mathd_numbertheory_237 : (∑ k ∈ (Finset.range 101), k) % 6 = 4 := by
  ac_rfl
#print axioms mathd_numbertheory_237

theorem algebra_sqineq_at2malt1 (a : ℝ) : a * (2 - a) ≤ 1 := by
  linarith only [sq_nonneg (a - 1)]
#print axioms algebra_sqineq_at2malt1

theorem mathd_algebra_137 (x : ℕ) (h₀ : ↑x + (4:ℝ) / (100:ℝ) * ↑x = 598) : x = 575 := by
  exact_mod_cast (show (x : Real) = 575 by linarith)
#print axioms mathd_algebra_137

theorem mathd_algebra_129 (a : ℝ) (h₀ : a ≠ 0) (h₁ : 8⁻¹ / 4⁻¹ - a⁻¹ = 1) : a = -2 := by
  grind
#print axioms mathd_algebra_129

theorem mathd_algebra_246 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = a * x^4 - b * x^2 + x + 5) (h₂ : f (-3) = 2) : f 3 = 8 := by
  grind
#print axioms mathd_algebra_246

theorem mathd_algebra_276 (a b : ℤ) (h₀ : ∀ x : ℝ, 10 * x^2 - x - 24 = (a * x - 8) * (b * x + 3)) : a * b + b = 12 := by
  have hplus := h₀ 1
  have hminus := h₀ (-1)
  have hprod : (a : Real) * b = 10 := by linarith only [hplus, hminus]
  have hlin : 3 * (a : Real) + (-8)*b = -1 := by linarith only [hplus, hminus]
  norm_cast at hprod hlin
  have hroots : (b - (2)) * ((-8) * b + (-15)) = 0 := by grind
  rcases mul_eq_zero.mp hroots with hx | hx <;> omega
#print axioms mathd_algebra_276

theorem numbertheory_4x3m7y3neq2003 (x y : ℤ) : 4 * x^3 - 7 * y^3 ≠ 2003 := by
  have hmod0 : x^3%7=0 ∨ x^3%7=1 ∨ x^3%7=6 := by
    have hpow (x : Int) (k : Nat) : x ^ k % 7 = (x % 7) ^ k % 7 := by
      induction k with
      | zero => simp only [Int.pow_zero]
      | succ k ih =>
        rw [Int.pow_succ, Int.mul_emod, ih, Int.pow_succ,
            Int.mul_emod ((x % 7) ^ k) (x % 7), Int.emod_emod]
    have htab : ∀ j0 : Nat, j0 < 7 → (((j0 : Int) ^ 3) % 7) = 0 ∨ (((j0 : Int) ^ 3) % 7) = 1 ∨ (((j0 : Int) ^ 3) % 7) = 6 := by decide
    have hrow := htab (x % 7).toNat (by omega)
    rw [Int.toNat_of_nonneg (show 0 ≤ x % 7 by omega)] at hrow
    have hres : ((x ^ 3) : Int) % 7 = 0 ∨ ((x ^ 3) : Int) % 7 = 1 ∨ ((x ^ 3) : Int) % 7 = 6 := by
      rw [hpow x 3]
      exact hrow
    exact hres
  omega
#print axioms numbertheory_4x3m7y3neq2003

theorem mathd_algebra_296 : abs (((3491 - 60) * (3491 + 60) - 3491^2):ℤ) = 3600 := by
  norm_num
#print axioms mathd_algebra_296

theorem numbertheory_notEquiv2i2jasqbsqdiv8 : ¬ (∀ a b : ℤ, (∃ i j, a = 2*i ∧ b=2*j) ↔ (∃ k, a^2 + b^2 = 8*k)) := by
  intro hiff
  obtain ⟨k,hk⟩ := (hiff 0 2).mp ⟨0,1,by decide⟩
  omega
#print axioms numbertheory_notEquiv2i2jasqbsqdiv8

theorem mathd_numbertheory_521 (m n : ℕ) (h₀ : Even m) (h₁ : Even n) (h₂ : m - n = 2) (h₃ : m * n = 288) : m = 18 := by
  have hsum : m = n + 2 := by omega
  have hy : n = 16 := by nlinarith
  omega
#print axioms mathd_numbertheory_521

theorem mathd_algebra_270 (f : ℝ → ℝ) (h₀ : ∀ x, x ≠ -2 -> f x = 1 / (x + 2)) : f (f 1) = 3/7 := by
  grind
#print axioms mathd_algebra_270

theorem numbertheory_2pownm1prime_nprime (n : ℕ) (h₀ : 0 < n) (h₁ : Nat.Prime (2^n - 1)) : Nat.Prime n := by
  have hf := Nat.prime_def_lt'.mp h₁
  apply Nat.prime_def_lt'.mpr
  constructor
  · by_contra hc
    have hsmall : n ≤ 1 := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hsmall
    omega
  · intro d hd hdn hdvd
    have ll : 2^2 ≤ 2^d := Nat.pow_le_pow_right (by decide) hd
    have lt : 2^d < 2^n := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mpr hdn
    exact hf.2 (2^d-1) (by omega) (by omega) ((Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1 < (2:Nat))).mpr hdvd)
#print axioms numbertheory_2pownm1prime_nprime

theorem algebra_absxm1pabsxpabsxp1eqxp2_0leqxleq1 (x : ℝ) (h₀ : abs (x - 1) + abs x + abs (x + 1) = x + 2) : 0 ≤ x ∧ x ≤ 1 := by
  grind
#print axioms algebra_absxm1pabsxpabsxp1eqxp2_0leqxleq1

theorem algebra_abpbcpcageq3_sumaonsqrtapbgeq3onsqrt2 (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) (h₁ : 3 ≤ a * b + b * c + c * a) : 3 / Real.sqrt 2 ≤ a / Real.sqrt (a + b) + b / Real.sqrt (b + c) + c / Real.sqrt (c + a) := by
  rcases h₀ with ⟨hx,hy,hz⟩
  let d : Real := 3/Real.sqrt 2
  let r : Real := (a+b+c)/d
  have dp : 0 < d := by unfold d; positivity
  have rp : 0 < r := by unfold r; positivity
  have ds : d^2 = 9/2 := by
    unfold d
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have tangent (u v : Real) (hu : 0 < u) (hv : 0 < v) :
      3*r^2*u - u*(u+v) ≤ 2*r^3*(u/Real.sqrt (u+v)) := by
    have ht := Real.sqrt_pos.mpr (add_pos hu hv)
    rw [← mul_div_assoc, le_div_iff₀ ht]
    have hq := Real.sq_sqrt (add_pos hu hv).le
    linarith only [mul_nonneg hu.le (mul_nonneg (sq_nonneg (r - Real.sqrt (u+v))) (show 0 ≤ 2*r+Real.sqrt (u+v) by positivity)), congrArg (fun t : Real => u*t*Real.sqrt (u+v)) hq]
  have main : 0 ≤ r^2*(a+b+c) - (a+b+c)^2 + 3 := by
    unfold r
    rw [div_pow, ds]
    linarith only [mul_nonneg (sq_nonneg ((a+b+c) - 2*(9/2)/3)) (show 0 ≤ (a+b+c)+(9/2)/3 by positivity)]
  have rd : r*d = (a+b+c) := div_mul_cancel₀ _ dp.ne'
  apply (mul_le_mul_iff_right₀ (show 0 < 2*r^3 by positivity)).mp
  change 2*r^3*d ≤ _
  linarith only [tangent a b hx hy, tangent b c hy hz, tangent c a hz hx, main, h₁, congrArg (fun t : Real => r^2*t) rd]
#print axioms algebra_abpbcpcageq3_sumaonsqrtapbgeq3onsqrt2

theorem mathd_algebra_153 (n : ℝ) (h₀ : n = 1 / 3) : Int.floor (10 * n) + Int.floor (100 * n) + Int.floor (1000 * n) + Int.floor (10000 * n) = 3702 := by
  rw [h₀] <;> first | norm_num | ring
#print axioms mathd_algebra_153

theorem mathd_numbertheory_343 : (∏ k ∈ Finset.range 6, (2 * k + 1)) % 10 = 5 := by
  norm_num [Finset.prod_range_succ] at * <;> first | omega | linarith | grind
#print axioms mathd_numbertheory_343

theorem mathd_algebra_139 (s : ℝ → ℝ → ℝ) (h₀ : ∀ x, ∀ y, x≠0 -> y≠0 -> s x y = (1/y - 1/x) / (x-y)) : s 3 11 = 1/33 := by
  grind
#print axioms mathd_algebra_139

theorem algebra_9onxpypzleqsum2onxpy (x y z : ℝ) (h₀ : 0 < x ∧ 0 < y ∧ 0 < z) : 9 / (x + y + z) ≤ 2 / (x + y) + 2 / (y + z) + 2 / (z + x) := by
  rcases h₀ with ⟨hPart0_0, hPart0_1, hPart0_2⟩
  field_simp
  linarith only [mul_nonneg (show 0 ≤ (x+y) by positivity) (sq_nonneg ((y+z)-(z+x))), mul_nonneg (show 0 ≤ (y+z) by positivity) (sq_nonneg ((z+x)-(x+y))), mul_nonneg (show 0 ≤ (z+x) by positivity) (sq_nonneg ((x+y)-(y+z)))]
#print axioms algebra_9onxpypzleqsum2onxpy

theorem mathd_algebra_170 (S : Finset ℤ) (h₀ : ∀ (n : ℤ), n ∈ S ↔ abs (n - 2) ≤ 5 + 6 / 10) : S.card = 11 := by
  have hset : S = {-3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7} := by
    ext i
    rw [h₀]
    simp [abs_le]
    omega
  rw [hset]
  decide
#print axioms mathd_algebra_170

theorem mathd_algebra_184 (a b : NNReal) (h₀ : 0 < a ∧ 0 < b) (h₁ : (a^2) = 6*b) (h₂ : (a^2) = 54/b) : a = 3 * NNReal.sqrt 2 := by
  rcases h₀ with ⟨hPart0_0, hPart0_1⟩
  have hPos : 0 < b := by positivity
  have hProd := (eq_div_iff hPos.ne').mp h₂
  rw [h₁] at hProd
  have hReal := congrArg (fun t : NNReal => (t : Real)) hProd
  push_cast at hReal
  have hRoot : b = 3 := by
    apply NNReal.coe_injective
    push_cast
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    linarith only [hReal]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [h₁,hRoot,mul_pow,NNReal.sq_sqrt]
  norm_num
#print axioms mathd_algebra_184

theorem mathd_algebra_171 (f : ℝ → ℝ) (h₀ : ∀x, f x = 5 * x + 4) : f 1 = 9 := by
  grind
#print axioms mathd_algebra_171

theorem mathd_algebra_143 (f g : ℝ → ℝ) (h₀ : ∀ x, f x = x + 1) (h₁ : ∀ x, g x = x^2 + 3) : f (g 2) = 8 := by
  grind
#print axioms mathd_algebra_143

theorem algebra_apbpceq2_abpbcpcaeq1_aleq1on3anbleq1ancleq4on3 (a b c : ℝ) (h₀ : a ≤ b ∧ b ≤ c) (h₁ : a + b + c = 2) (h₂ : a * b + b * c + c * a = 1) : 0 ≤ a ∧ a ≤ 1 / 3 ∧ 1 / 3 ≤ b ∧ b ≤ 1 ∧ 1 ≤ c ∧ c ≤ 4 / 3 := by
  rcases h₀ with ⟨hab,hbc⟩
  have hac := le_trans hab hbc
  have hS := congrArg (fun t : Real => t^2) h₁
  have hT0 := congrArg (fun t : Real => a*t) h₁
  have hT1 := congrArg (fun t : Real => b*t) h₁
  have hT2 := congrArg (fun t : Real => c*t) h₁
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [h₂, hT0, hS, sq_nonneg (b-c), sq_nonneg (a-(0))]
  · by_contra! hOutside
    have hAcross : a < (1) := by linarith only [hab,hbc,h₁]
    linarith only [h₂, hT0, mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hac), mul_pos (sub_pos.mpr hOutside) (sub_pos.mpr hAcross)]
  · linarith only [h₂, hT1, mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc), sq_nonneg (b-(1/3))]
  · linarith only [h₂, hT1, mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc), sq_nonneg (b-(1))]
  · by_contra! hOutside
    have hAcross : (1/3) < c := by linarith only [hab,hbc,h₁]
    linarith only [h₂, hT2, mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hac), mul_pos (sub_pos.mpr hOutside) (sub_pos.mpr hAcross)]
  · linarith only [h₂, hT2, hS, sq_nonneg (a-b), sq_nonneg (c-(4/3))]
#print axioms algebra_apbpceq2_abpbcpcaeq1_aleq1on3anbleq1ancleq4on3


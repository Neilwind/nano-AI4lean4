import Std

set_option autoImplicit false

theorem mathd_algebra_125 (x y : Nat) (h₀ : 0 < x ∧ 0 < y) (h₁ : 5 * x = y) (h₂ : (↑x - (3:Int)) + (y - (3:Int)) = 30) : x = 6 := by
  omega
#print axioms mathd_algebra_125

theorem mathd_algebra_304 : 91^2 = 8281 := by
  decide
#print axioms mathd_algebra_304

theorem mathd_numbertheory_1124 (n : Nat) (h₀ : n ≤ 9) (h₁ : 18∣374 * 10 + n) : n = 4 := by
  omega
#print axioms mathd_numbertheory_1124

theorem mathd_numbertheory_175 : (2^2010) % 10 = 4 := by
  grind
#print axioms mathd_numbertheory_175

theorem mathd_numbertheory_185 (n : Nat) (h₀ : n % 5 = 3) : (2 * n) % 5 = 1 := by
  omega
#print axioms mathd_numbertheory_185

theorem mathd_numbertheory_207 : 8 * 9^2 + 5 * 9 + 2 = 695 := by
  grind
#print axioms mathd_numbertheory_207

theorem mathd_numbertheory_212 : (16^17 * 17^18 * 18^19) % 10 = 8 := by
  grind
#print axioms mathd_numbertheory_212

theorem mathd_numbertheory_229 : (5^30) % 7 = 1 := by
  grind
#print axioms mathd_numbertheory_229

theorem mathd_numbertheory_235 : (29 * 79 + 31 * 81) % 10 = 2 := by
  decide
#print axioms mathd_numbertheory_235

theorem mathd_numbertheory_247 (n : Nat) (h₀ : (3 * n) % 11 = 2) : n % 11 = 8 := by
  omega
#print axioms mathd_numbertheory_247

theorem mathd_numbertheory_254 : (239 + 174 + 83) % 10 = 6 := by
  decide
#print axioms mathd_numbertheory_254

theorem mathd_numbertheory_293 (n : Nat) (h₀ : n ≤ 9) (h₁ : 11∣20 * 100 + 10 * n + 7) : n = 5 := by
  omega
#print axioms mathd_numbertheory_293

theorem mathd_numbertheory_299 : (1 * 3 * 5 * 7 * 9 * 11 * 13) % 10 = 5 := by
  grind
#print axioms mathd_numbertheory_299

theorem mathd_numbertheory_314 (r n : Nat) (h₀ : r = 1342 % 13) (h₁ : 0 < n) (h₂ : 1342∣n) (h₃ : n % 13 < r) : 6710 ≤ n := by
  induction r <;> simp_all <;> grind
#print axioms mathd_numbertheory_314

theorem mathd_numbertheory_320 (n : Nat) (h₀ : n < 101) (h₁ : 101 ∣ (123456 - n)) : n = 34 := by
  omega
#print axioms mathd_numbertheory_320

theorem mathd_numbertheory_328 : (5^999999) % 7 = 6 := by
  grind
#print axioms mathd_numbertheory_328

theorem mathd_numbertheory_34 (x: Nat) (h₀ : x < 100) (h₁ : x*9 % 100 = 1) : x = 89 := by
  omega
#print axioms mathd_numbertheory_34

theorem mathd_numbertheory_342 : 54 % 6 = 0 := by
  decide
#print axioms mathd_numbertheory_342

theorem mathd_numbertheory_345 : (2000 + 2001 + 2002 + 2003 + 2004 + 2005 + 2006) % 7 = 0 := by
  decide
#print axioms mathd_numbertheory_345

theorem mathd_numbertheory_430 (a b c : Nat) (h₀ : 1 ≤ a ∧ a ≤ 9) (h₁ : 1 ≤ b ∧ b ≤ 9) (h₂ : 1 ≤ c ∧ c ≤ 9) (h₃ : a ≠ b) (h₄ : a ≠ c) (h₅ : b ≠ c) (h₆ : a + b = c) (h₇ : 10 * a + a - b = 2 * c) (h₈ : c * b = 10 * a + a + a) : a + b + c = 8 := by
  grind
#print axioms mathd_numbertheory_430

theorem mathd_numbertheory_483 (a : Nat → Nat) (h₀ : a 1 = 1) (h₁ : a 2 = 1) (h₂ : ∀ n, a (n + 2) = a (n + 1) + a n) : (a 100) % 4 = 3 := by
  simp_all
#print axioms mathd_numbertheory_483

theorem mathd_numbertheory_517 : (121 * 122 * 123) % 4 = 2 := by
  decide
#print axioms mathd_numbertheory_517

theorem mathd_numbertheory_551 : 1529 % 6 = 5 := by
  decide
#print axioms mathd_numbertheory_551

theorem mathd_numbertheory_559 (x y : Nat) (h₀ : x % 3 = 2) (h₁ : y % 5 = 4) (h₂ : x % 10 = y % 10) : 14 ≤ x := by
  omega
#print axioms mathd_numbertheory_559

theorem mathd_numbertheory_582 (n : Nat) (h₀ : 0 < n) (h₁ : 3∣n) : ((n + 4) + (n + 6) + (n + 8)) % 9 = 0 := by
  omega
#print axioms mathd_numbertheory_582

theorem mathd_numbertheory_66 : 194 % 11 = 7 := by
  decide
#print axioms mathd_numbertheory_66

theorem mathd_numbertheory_728 : (29^13 - 5^13) % 7 = 3 := by
  decide
#print axioms mathd_numbertheory_728

theorem mathd_numbertheory_765 (x : Int) (h₀ : x < 0) (h₁ : (24 * x) % 1199 = 15) : x ≤ -449 := by
  omega
#print axioms mathd_numbertheory_765

theorem mathd_numbertheory_769 : (129^34 + 96^38) % 11 = 9 := by
  grind
#print axioms mathd_numbertheory_769

theorem mathd_numbertheory_85 : 1 * 3^3 + 2 * 3^2 + 2*3 + 2 = 53 := by
  decide
#print axioms mathd_numbertheory_85

theorem mathd_numbertheory_99 (n : Nat) (h₀ : (2 * n) % 47 = 15) : n % 47 = 31 := by
  omega
#print axioms mathd_numbertheory_99


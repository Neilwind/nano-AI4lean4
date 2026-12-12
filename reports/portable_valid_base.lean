import Std

set_option autoImplicit false

theorem mathd_algebra_123 (a b : Nat) (h₀ : 0 < a ∧ 0 < b) (h₁ : a + b = 20) (h₂ : a = 3 * b) : a - b = 10 := by
  omega
#print axioms mathd_algebra_123

theorem mathd_algebra_144 (a b c d : Nat) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) (h₀ : (c : Int) - b = d) (h₁ : (b : Int) - a = d) (h₂ : a + b + c = 60) (h₃ : a + b > c) : d < 10 := by
  omega
#print axioms mathd_algebra_144

theorem mathd_algebra_15 (s : Nat → Nat → Nat) (h₀ : ∀ a b, 0 < a ∧ 0 < b → s a b = a ^ (b : Nat) + b ^ (a : Nat)) : s 2 6 = 100 := by
  rw [h₀]
  all_goals first | omega | grind | simp_all
#print axioms mathd_algebra_15

theorem mathd_numbertheory_101 : 17 * 18 % 4 = 2 := by
  decide
#print axioms mathd_numbertheory_101

theorem mathd_numbertheory_102 : 2 ^ 8 % 5 = 1 := by
  decide
#print axioms mathd_numbertheory_102

theorem mathd_numbertheory_110 (a b : Nat) (h₀ : 0 < a ∧ 0 < b ∧ b ≤ a) (h₁ : (a + b) % 10 = 2) (h₂ : (2 * a + b) % 10 = 1) : (a - b) % 10 = 6 := by
  omega
#print axioms mathd_numbertheory_110

theorem mathd_numbertheory_132 : 2004 % 12 = 0 := by
  decide
#print axioms mathd_numbertheory_132

theorem mathd_numbertheory_136 (n : Nat) (h₀ : 123 * n + 17 = 39500) : n = 321 := by
  omega
#print axioms mathd_numbertheory_136

theorem mathd_numbertheory_188 : Nat.gcd 180 168 = 12 := by
  decide
#print axioms mathd_numbertheory_188

theorem mathd_numbertheory_198 : 5 ^ 2005 % 100 = 25 := by
  grind
#print axioms mathd_numbertheory_198

theorem mathd_numbertheory_200 : 139 % 11 = 7 := by
  decide
#print axioms mathd_numbertheory_200

theorem mathd_numbertheory_202 : (19 ^ 19 + 99 ^ 99) % 10 = 8 := by
  decide
#print axioms mathd_numbertheory_202

theorem mathd_numbertheory_236 : 1999 ^ 2000 % 5 = 1 := by
  grind
#print axioms mathd_numbertheory_236

theorem mathd_numbertheory_269 : (2005 ^ 2 + 2005 ^ 0 + 2005 ^ 0 + 2005 ^ 5) % 100 = 52 := by
  decide
#print axioms mathd_numbertheory_269

theorem mathd_numbertheory_284 (a b : Nat) (h₀ : 1 ≤ a ∧ a ≤ 9 ∧ b ≤ 9) (h₁ : 10 * a + b = 2 * (a + b)) : 10 * a + b = 18 := by
  omega
#print axioms mathd_numbertheory_284

theorem mathd_numbertheory_30 : (33818 ^ 2 + 33819 ^ 2 + 33820 ^ 2 + 33821 ^ 2 + 33822 ^ 2) % 17 = 0 := by
  decide
#print axioms mathd_numbertheory_30

theorem mathd_numbertheory_33 (n : Nat) (h₀ : n < 398) (h₁ : n * 7 % 398 = 1) : n = 57 := by
  omega
#print axioms mathd_numbertheory_33

theorem mathd_numbertheory_335 (n : Nat) (h₀ : n % 7 = 5) : 5 * n % 7 = 4 := by
  omega
#print axioms mathd_numbertheory_335

theorem mathd_numbertheory_37 : Nat.lcm 9999 100001 = 90900909 := by
  decide
#print axioms mathd_numbertheory_37

theorem mathd_numbertheory_370 (n : Nat) (h₀ : n % 7 = 3) : (2 * n + 1) % 7 = 0 := by
  omega
#print axioms mathd_numbertheory_370

theorem mathd_numbertheory_45 : Nat.gcd 6432 132 + 11 = 23 := by
  decide
#print axioms mathd_numbertheory_45

theorem mathd_numbertheory_458 (n : Nat) (h₀ : n % 8 = 7) : n % 4 = 3 := by
  omega
#print axioms mathd_numbertheory_458

theorem mathd_numbertheory_640 : (91145 + 91146 + 91147 + 91148) % 4 = 2 := by
  decide
#print axioms mathd_numbertheory_640

theorem mathd_numbertheory_81 : 71 % 3 = 2 := by
  decide
#print axioms mathd_numbertheory_81

theorem mathd_numbertheory_92 (n : Nat) (h₀ : 5 * n % 17 = 8) : n % 17 = 5 := by
  omega
#print axioms mathd_numbertheory_92

theorem mathd_numbertheory_961 : 2003 % 11 = 1 := by
  decide
#print axioms mathd_numbertheory_961


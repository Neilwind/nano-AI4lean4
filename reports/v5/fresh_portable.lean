import Std

set_option autoImplicit false

theorem fresh_portable_01 : Nat.gcd 1764 1386 = 126 ∧ Nat.lcm 1764 1386 = 19404 := by
  decide
#print axioms fresh_portable_01

theorem fresh_portable_02 : ((37 : Nat) ^ 81 + 13 ^ 37) % 41 = 8 := by
  decide
#print axioms fresh_portable_02

theorem fresh_portable_03 (n : Nat) (hq : n / 17 = 23) (hr : n % 17 = 8) : n = 399 := by
  omega
#print axioms fresh_portable_03

theorem fresh_portable_04 (a b : Nat) (ha : a < 10) (hb : b < 10) (hs : a + b = 13) (hd : 10 * a + b = 10 * b + a + 27) : 10 * a + b = 85 := by
  omega
#print axioms fresh_portable_04

theorem fresh_portable_05 (x : Int) (h₁ : x % 12 = 7) (h₂ : x % 18 = 13) : x % 36 = 31 := by
  omega
#print axioms fresh_portable_05

theorem fresh_portable_06 (n : Nat) (h₁ : n - 19 = 0) (h₂ : n % 6 = 2) (h₃ : 10 < n) : n = 14 := by
  omega
#print axioms fresh_portable_06

theorem fresh_portable_07 : ∀ n : Int, (n + 3) / 7 + (n + 10) / 7 = 2 * ((n + 3) / 7) + 1 := by
  intros
  omega
#print axioms fresh_portable_07

theorem fresh_portable_08 (a b : Nat) (ha : 9 ∣ 2 * a + b) (hb : 9 ∣ a + 2 * b) : 3 ∣ a ∧ 3 ∣ b := by
  omega
#print axioms fresh_portable_08

theorem fresh_portable_09 (n : Nat) : 8 ∣ (2 * n + 1) ^ 2 - 1 := by
  have htab : ∀ j0 : Nat, j0 < 8 → ((((((((2 : Nat) % 8) * j0) % 8) + ((1 : Nat) % 8)) % 8) ^ 2) % 8) = ((1 : Nat) % 8) := by decide
  have hrow := htab (n % 8) (by omega)
  have hres : ((((2 * n) + 1) ^ 2) : Nat) % 8 = (1 : Nat) % 8 := by
    rw [Nat.pow_mod ((2 * n) + 1) 2 8, Nat.add_mod (2 * n) 1 8, Nat.mul_mod 2 n 8]
    exact hrow
  omega
#print axioms fresh_portable_09

theorem fresh_portable_10 (n : Nat) : Nat.gcd (7 * n + 3) (5 * n + 2) = 1 := by
  have hdelta := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left (7 * n + 3) (5 * n + 2)) 5) (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right (7 * n + 3) (5 * n + 2)) 7)
  rw [show 5 * (7 * n + 3) - 7 * (5 * n + 2) = 1 by omega] at hdelta
  exact Nat.eq_one_of_dvd_one hdelta
#print axioms fresh_portable_10

theorem fresh_portable_11 (n : Int) : n ^ 4 % 5 = 0 ∨ n ^ 4 % 5 = 1 := by
  have hpow (x : Int) (k : Nat) : x ^ k % 5 = (x % 5) ^ k % 5 := by
    induction k with
    | zero => simp only [Int.pow_zero]
    | succ k ih =>
      rw [Int.pow_succ, Int.mul_emod, ih, Int.pow_succ,
          Int.mul_emod ((x % 5) ^ k) (x % 5), Int.emod_emod]
  have htab : ∀ j0 : Nat, j0 < 5 → (((j0 : Int) ^ 4) % 5) = 0 ∨ (((j0 : Int) ^ 4) % 5) = 1 := by decide
  have hrow := htab (n % 5).toNat (by omega)
  rw [Int.toNat_of_nonneg (show 0 ≤ n % 5 by omega)] at hrow
  have hres : ((n ^ 4) : Int) % 5 = 0 ∨ ((n ^ 4) : Int) % 5 = 1 := by
    rw [hpow n 4]
    exact hrow
  exact hres
#print axioms fresh_portable_11

theorem fresh_portable_12 (a b c : Nat) (h₁ : a ∣ b) (h₂ : b ∣ c) : a ∣ b ^ 2 + c ^ 3 := by
  exact Nat.dvd_add (show a ∣ (b ^ 2) by rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd (h₁) _) (show a ∣ (c ^ 3) by rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (h₁) h₂) _)
#print axioms fresh_portable_12

theorem fresh_portable_13 (x y : Int) (hp : x * y = -36) (hs : x + y = 5) : (x - y) ^ 2 = 169 := by
  grind
#print axioms fresh_portable_13

theorem fresh_portable_14 : ∃ a b : Nat, 13 * a + 17 * b = 171 ∧ a < b := by
  exact ⟨4, 7, by decide⟩
#print axioms fresh_portable_14

theorem fresh_portable_15 (n : Nat) (h : (n + 3) * (n + 8) = 150) : n = 7 := by
  by_cases hlo : n < 7
  · have := Nat.mul_le_mul (show n+3 ≤ 10-1 by omega) (show n+8 ≤ 15-1 by omega)
    omega
  by_cases hhi : 7 < n
  · have := Nat.mul_le_mul (show 11 ≤ n+3 by omega) (show 16 ≤ n+8 by omega)
    omega
  omega
#print axioms fresh_portable_15

theorem fresh_portable_16 (a b : Nat) (h₁ : a + b = 39) (h₂ : Nat.gcd a b = 13) (h₃ : a < b) : a = 13 ∧ b = 26 := by
  have hdiv := Nat.gcd_dvd a b
  rw [h₂] at hdiv
  have hpos_left : a ≠ 0 := by
    intro hz
    rw [hz, Nat.gcd_zero_left] at h₂
    omega
  omega
#print axioms fresh_portable_16


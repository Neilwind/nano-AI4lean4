import Std

set_option autoImplicit false

theorem mathd_algebra_125 (x y : Nat) (h₀ : 0 < x ∧ 0 < y) (h₁ : 5 * x = y) (h₂ : (↑x - (3:Int)) + (y - (3:Int)) = 30) : x = 6 := by
  omega
#print axioms mathd_algebra_125

theorem mathd_algebra_304 : 91^2 = 8281 := by
  decide
#print axioms mathd_algebra_304

theorem mathd_numbertheory_100 (n : Nat) (h₀ : 0 < n) (h₁ : Nat.gcd n 40 = 10) (h₂ : Nat.lcm n 40 = 280) : n = 70 := by
  have hprod := Nat.gcd_mul_lcm n 40
  rw [h₁, h₂] at hprod
  omega
#print axioms mathd_numbertheory_100

theorem mathd_numbertheory_1124 (n : Nat) (h₀ : n ≤ 9) (h₁ : 18∣374 * 10 + n) : n = 4 := by
  omega
#print axioms mathd_numbertheory_1124

theorem mathd_numbertheory_175 : (2^2010) % 10 = 4 := by
  grind
#print axioms mathd_numbertheory_175

theorem mathd_numbertheory_185 (n : Nat) (h₀ : n % 5 = 3) : (2 * n) % 5 = 1 := by
  have nres0 : ((2 * n) : Nat) % 5 = 1 := by
    rw [Nat.mul_mod, h₀] <;> decide
  exact nres0
#print axioms mathd_numbertheory_185

theorem mathd_numbertheory_207 : 8 * 9^2 + 5 * 9 + 2 = 695 := by
  decide
#print axioms mathd_numbertheory_207

theorem mathd_numbertheory_212 : (16^17 * 17^18 * 18^19) % 10 = 8 := by
  rfl
#print axioms mathd_numbertheory_212

theorem mathd_numbertheory_222 (b : Nat) (h₀ : Nat.lcm 120 b = 3720) (h₁ : Nat.gcd 120 b = 8) : b = 248 := by
  have hprod := Nat.gcd_mul_lcm 120 b
  rw [h₁, h₀] at hprod
  omega
#print axioms mathd_numbertheory_222

theorem mathd_numbertheory_229 : (5^30) % 7 = 1 := by
  rfl
#print axioms mathd_numbertheory_229

theorem mathd_numbertheory_234 (a b : Nat) (h₀ : 1 ≤ a ∧ a ≤ 9 ∧ b ≤ 9) (h₁ : (10 * a + b)^3 = 912673) : a + b = 16 := by
  have he : ((10 * a + b)) ^ 3 = 97 ^ 3 := by rw [h₁] <;> decide
  have := (Nat.pow_left_inj (by decide : (3 : Nat) ≠ 0)).mp he
  omega
#print axioms mathd_numbertheory_234

theorem mathd_numbertheory_235 : (29 * 79 + 31 * 81) % 10 = 2 := by
  decide
#print axioms mathd_numbertheory_235

theorem mathd_numbertheory_247 (n : Nat) (h₀ : (3 * n) % 11 = 2) : n % 11 = 8 := by
  omega
#print axioms mathd_numbertheory_247

theorem mathd_numbertheory_254 : (239 + 174 + 83) % 10 = 6 := by
  decide
#print axioms mathd_numbertheory_254

theorem mathd_numbertheory_277 (m n : Nat) (h₀ : Nat.gcd m n = 6) (h₁ : Nat.lcm m n = 126) : 60 ≤ m + n := by
  have hA := Nat.gcd_dvd_left m n
  have hB := Nat.gcd_dvd_right m n
  rw [h₀] at hA hB
  have hprod := Nat.gcd_mul_lcm m n
  rw [h₀, h₁] at hprod
  have hp : m * n = 756 := by omega
  have hd := Nat.gcd_dvd m n
  have hleft : 6 ∣ m := by omega
  have hright : 6 ∣ n := by omega
  have htab : ∀ i : Nat, i < 28 → 1 ≤ i → i ∣ 756 → 6 ∣ i → 60 ≤ i + (756 / i) := by decide
  rcases Nat.le_total m n with hle | hle
  · have he : m * n = 756 := by exact hp
    have hs : m * m ≤ 756 := he ▸ Nat.mul_le_mul_left m hle
    have hb : m < 28 := by
      apply Nat.lt_of_not_le
      intro hbad
      have := Nat.mul_le_mul hbad hbad
      omega
    have hx : m ≠ 0 := by intro hz; rw [hz, Nat.zero_mul] at he; contradiction
    have hv := htab m hb (by omega) (he ▸ Nat.dvd_mul_right m n) hleft
    rw [← he, Nat.mul_div_cancel_left _ (by omega)] at hv
    omega
  · have he : n * m = 756 := by rw [Nat.mul_comm, hp]
    have hs : n * n ≤ 756 := he ▸ Nat.mul_le_mul_left n hle
    have hb : n < 28 := by
      apply Nat.lt_of_not_le
      intro hbad
      have := Nat.mul_le_mul hbad hbad
      omega
    have hx : n ≠ 0 := by intro hz; rw [hz, Nat.zero_mul] at he; contradiction
    have hv := htab n hb (by omega) (he ▸ Nat.dvd_mul_right n m) hright
    rw [← he, Nat.mul_div_cancel_left _ (by omega)] at hv
    omega
#print axioms mathd_numbertheory_277

theorem mathd_numbertheory_293 (n : Nat) (h₀ : n ≤ 9) (h₁ : 11∣20 * 100 + 10 * n + 7) : n = 5 := by
  omega
#print axioms mathd_numbertheory_293

theorem mathd_numbertheory_296 (n : Nat) (h₀ : 2 ≤ n) (h₁ : ∃ x, x^3 = n) (h₂ : ∃ t, t^4 = n) : 4096 ≤ n := by
  apply Nat.le_of_not_lt
  intro hlt
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  have hu' : u < 16 := (Nat.pow_lt_pow_iff_left (by decide : (3 : Nat) ≠ 0)).mp (by rw [hu]; omega)
  have hv' : v < 8 := (Nat.pow_lt_pow_iff_left (by decide : (4 : Nat) ≠ 0)).mp (by rw [hv]; omega)
  have ht : ∀ i : Nat, i < 16 → ∀ j : Nat, j < 8 → i ^ 3 = j ^ 4 → i ^ 3 ≤ 1 := by decide
  have := ht u hu' v hv' (hu.trans hv.symm)
  omega
#print axioms mathd_numbertheory_296

theorem mathd_numbertheory_299 : (1 * 3 * 5 * 7 * 9 * 11 * 13) % 10 = 5 := by
  decide
#print axioms mathd_numbertheory_299

theorem mathd_numbertheory_314 (r n : Nat) (h₀ : r = 1342 % 13) (h₁ : 0 < n) (h₂ : 1342∣n) (h₃ : n % 13 < r) : 6710 ≤ n := by
  grind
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

theorem mathd_numbertheory_435 (k : Nat) (h₀ : 0 < k) (h₁ : ∀ n, Nat.gcd (6 * n + k) (6 * n + 3) = 1) (h₂ : ∀ n, Nat.gcd (6 * n + k) (6 * n + 2) = 1) (h₃ : ∀ n, Nat.gcd (6 * n + k) (6 * n + 1) = 1) : 5 ≤ k := by
  apply Nat.le_of_not_lt
  intro hsmall
  have ht : ∀ k : Nat, k < 5 → ¬ ((0 < k) ∧ (Nat.gcd (6 * 0 + k) (6 * 0 + 3) = 1) ∧ (Nat.gcd (6 * 1 + k) (6 * 1 + 3) = 1) ∧ (Nat.gcd (6 * 0 + k) (6 * 0 + 2) = 1) ∧ (Nat.gcd (6 * 1 + k) (6 * 1 + 2) = 1) ∧ (Nat.gcd (6 * 0 + k) (6 * 0 + 1) = 1) ∧ (Nat.gcd (6 * 1 + k) (6 * 1 + 1) = 1)) := by set_option synthInstance.maxSize 512 in decide
  exact ht k hsmall ⟨h₀, (h₁ 0), (h₁ 1), (h₂ 0), (h₂ 1), (h₃ 0), (h₃ 1)⟩
#print axioms mathd_numbertheory_435

theorem mathd_numbertheory_483 (a : Nat → Nat) (h₀ : a 1 = 1) (h₁ : a 2 = 1) (h₂ : ∀ n, a (n + 2) = a (n + 1) + a n) : (a 100) % 4 = 3 := by
  simp_all
#print axioms mathd_numbertheory_483

theorem mathd_numbertheory_495 (a b : Nat) (h₀ : 0 < a ∧ 0 < b) (h₁ : a % 10 = 2) (h₂ : b % 10 = 4) (h₃ : Nat.gcd a b = 6) : 108 ≤ Nat.lcm a b := by
  have hA := Nat.gcd_dvd_left a b
  have hB := Nat.gcd_dvd_right a b
  rw [h₃] at hA hB
  have hprod := Nat.gcd_mul_lcm a b
  rw [h₃] at hprod
  have hbad : ¬ (a = 12 ∧ b = 24) := by
    rintro ⟨hu, hv⟩
    rw [hu, hv] at h₃
    exact (by decide : Nat.gcd 12 24 ≠ 6) h₃
  have hs : 42 ≤ a ∨ 54 ≤ b := by omega
  rcases hs with h | h
  · have := Nat.mul_le_mul h (show 24 ≤ b by omega)
    omega
  · have := Nat.mul_le_mul (show 12 ≤ a by omega) h
    omega
#print axioms mathd_numbertheory_495

theorem mathd_numbertheory_5 (n : Nat) (h₀ : 10 ≤ n) (h₁ : ∃ x, x^2 = n) (h₂ : ∃ t, t^3 = n) : 64 ≤ n := by
  apply Nat.le_of_not_lt
  intro hlt
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  have hu' : u < 8 := (Nat.pow_lt_pow_iff_left (by decide : (2 : Nat) ≠ 0)).mp (by rw [hu]; omega)
  have hv' : v < 4 := (Nat.pow_lt_pow_iff_left (by decide : (3 : Nat) ≠ 0)).mp (by rw [hv]; omega)
  have ht : ∀ i : Nat, i < 8 → ∀ j : Nat, j < 4 → i ^ 2 = j ^ 3 → i ^ 2 ≤ 1 := by decide
  have := ht u hu' v hv' (hu.trans hv.symm)
  omega
#print axioms mathd_numbertheory_5

theorem mathd_numbertheory_517 : (121 * 122 * 123) % 4 = 2 := by
  decide
#print axioms mathd_numbertheory_517

theorem mathd_numbertheory_541 (m n : Nat) (h₀ : 1 < m) (h₁ : 1 < n) (h₂ : m * n = 2005) : m + n = 406 := by
  have hprod := h₂
  have hp : m * n = 2005 := by omega
  have htab : ∀ i : Nat, i < 45 → 2 ≤ i → i ∣ 2005 → i + (2005 / i) = 406 := by decide
  rcases Nat.le_total m n with hle | hle
  · have he : m * n = 2005 := by exact hp
    have hs : m * m ≤ 2005 := he ▸ Nat.mul_le_mul_left m hle
    have hb : m < 45 := by
      apply Nat.lt_of_not_le
      intro hbad
      have := Nat.mul_le_mul hbad hbad
      omega
    have hx : m ≠ 0 := by intro hz; rw [hz, Nat.zero_mul] at he; contradiction
    have hv := htab m hb (by omega) (he ▸ Nat.dvd_mul_right m n)
    rw [← he, Nat.mul_div_cancel_left _ (by omega)] at hv
    omega
  · have he : n * m = 2005 := by rw [Nat.mul_comm, hp]
    have hs : n * n ≤ 2005 := he ▸ Nat.mul_le_mul_left n hle
    have hb : n < 45 := by
      apply Nat.lt_of_not_le
      intro hbad
      have := Nat.mul_le_mul hbad hbad
      omega
    have hx : n ≠ 0 := by intro hz; rw [hz, Nat.zero_mul] at he; contradiction
    have hv := htab n hb (by omega) (he ▸ Nat.dvd_mul_right n m)
    rw [← he, Nat.mul_div_cancel_left _ (by omega)] at hv
    omega
#print axioms mathd_numbertheory_541

theorem mathd_numbertheory_551 : 1529 % 6 = 5 := by
  decide
#print axioms mathd_numbertheory_551

theorem mathd_numbertheory_559 (x y : Nat) (h₀ : x % 3 = 2) (h₁ : y % 5 = 4) (h₂ : x % 10 = y % 10) : 14 ≤ x := by
  omega
#print axioms mathd_numbertheory_559

theorem mathd_numbertheory_582 (n : Nat) (h₀ : 0 < n) (h₁ : 3∣n) : ((n + 4) + (n + 6) + (n + 8)) % 9 = 0 := by
  omega
#print axioms mathd_numbertheory_582

theorem mathd_numbertheory_618 (n : Nat) (hn : n > 0) (p : Nat → Nat) (h₀ : ∀ x, p x = x^2 - x + 41) (h₁ : 1 < Nat.gcd (p n) (p (n+1))) : 41 ≤ n := by
  simp only [h₀] at h₁
  apply Nat.le_of_not_lt
  intro hsmall
  have ht : ∀ n : Nat, n < 41 → ¬ ((n > 0) ∧ (1 < Nat.gcd ((n^2 - n + 41)) (((n+1)^2 - (n+1) + 41)))) := by set_option synthInstance.maxSize 512 in decide
  exact ht n hsmall ⟨hn, h₁⟩
#print axioms mathd_numbertheory_618

theorem mathd_numbertheory_66 : 194 % 11 = 7 := by
  decide
#print axioms mathd_numbertheory_66

theorem mathd_numbertheory_711 (m n : Nat) (h₀ : 0 < m ∧ 0 < n) (h₁ : Nat.gcd m n = 8) (h₂ : Nat.lcm m n = 112) : 72 ≤ m + n := by
  have hA := Nat.gcd_dvd_left m n
  have hB := Nat.gcd_dvd_right m n
  rw [h₁] at hA hB
  have hprod := Nat.gcd_mul_lcm m n
  rw [h₁, h₂] at hprod
  have hp : m * n = 896 := by omega
  have hd := Nat.gcd_dvd m n
  have hleft : 8 ∣ m := by omega
  have hright : 8 ∣ n := by omega
  have htab : ∀ i : Nat, i < 30 → 1 ≤ i → i ∣ 896 → 8 ∣ i → 72 ≤ i + (896 / i) := by decide
  rcases Nat.le_total m n with hle | hle
  · have he : m * n = 896 := by exact hp
    have hs : m * m ≤ 896 := he ▸ Nat.mul_le_mul_left m hle
    have hb : m < 30 := by
      apply Nat.lt_of_not_le
      intro hbad
      have := Nat.mul_le_mul hbad hbad
      omega
    have hx : m ≠ 0 := by intro hz; rw [hz, Nat.zero_mul] at he; contradiction
    have hv := htab m hb (by omega) (he ▸ Nat.dvd_mul_right m n) hleft
    rw [← he, Nat.mul_div_cancel_left _ (by omega)] at hv
    omega
  · have he : n * m = 896 := by rw [Nat.mul_comm, hp]
    have hs : n * n ≤ 896 := he ▸ Nat.mul_le_mul_left n hle
    have hb : n < 30 := by
      apply Nat.lt_of_not_le
      intro hbad
      have := Nat.mul_le_mul hbad hbad
      omega
    have hx : n ≠ 0 := by intro hz; rw [hz, Nat.zero_mul] at he; contradiction
    have hv := htab n hb (by omega) (he ▸ Nat.dvd_mul_right n m) hright
    rw [← he, Nat.mul_div_cancel_left _ (by omega)] at hv
    omega
#print axioms mathd_numbertheory_711

theorem mathd_numbertheory_728 : (29^13 - 5^13) % 7 = 3 := by
  decide
#print axioms mathd_numbertheory_728

theorem mathd_numbertheory_765 (x : Int) (h₀ : x < 0) (h₁ : (24 * x) % 1199 = 15) : x ≤ -449 := by
  omega
#print axioms mathd_numbertheory_765

theorem mathd_numbertheory_769 : (129^34 + 96^38) % 11 = 9 := by
  rfl
#print axioms mathd_numbertheory_769

theorem mathd_numbertheory_85 : 1 * 3^3 + 2 * 3^2 + 2*3 + 2 = 53 := by
  decide
#print axioms mathd_numbertheory_85

theorem mathd_numbertheory_99 (n : Nat) (h₀ : (2 * n) % 47 = 15) : n % 47 = 31 := by
  omega
#print axioms mathd_numbertheory_99


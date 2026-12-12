import Std

set_option autoImplicit false

theorem challenge_std_01 : Nat.lcm 84 126 = Nat.gcd 756 1008 := by
  decide
#print axioms challenge_std_01

theorem challenge_std_02 : ((-407 : Int) % 23) * 23 + ((-407 : Int) / 23) = 143 := by
  decide
#print axioms challenge_std_02

theorem challenge_std_03 (a b : Nat) (h : b ≤ a) : (a - b) + (2 * b + 1) = a + b + 1 := by
  omega
#print axioms challenge_std_03

theorem challenge_std_04 (u v w : Int) (h : 5 * u + 3 ≤ v) (k : v < 2 * w) : 5 * u + 4 ≤ 2 * w := by
  omega
#print axioms challenge_std_04

theorem challenge_std_05 (m : Nat) : (m + 6) / 7 = m / 7 ∨ (m + 6) / 7 = m / 7 + 1 := by
  omega
#print axioms challenge_std_05

theorem challenge_std_06 (p q : Nat) : (p + q) ^ 3 = p ^ 3 + 3 * p ^ 2 * q + 3 * p * q ^ 2 + q ^ 3 := by
  grind
#print axioms challenge_std_06

theorem challenge_std_07 (x y : Int) : (2 * x + y) ^ 2 - (2 * x - y) ^ 2 = 8 * x * y := by
  grind
#print axioms challenge_std_07

theorem challenge_std_08 (t : Nat) (h : t % 9 = 4) (k : t < 40) (j : 19 < t) : t = 22 ∨ t = 31 := by
  omega
#print axioms challenge_std_08

theorem challenge_std_09 (n : Nat) (h : n * n < 121) : n ≤ 10 := by
  have hb : n < 11 := by
    apply Nat.lt_of_not_le
    intro hlarge
    have := Nat.mul_le_mul hlarge hlarge
    omega
  omega
#print axioms challenge_std_09

theorem challenge_std_10 (r s : Int) (h : r + s = 1) : r ^ 3 + s ^ 3 + 3 * r * s = 1 := by
  grind
#print axioms challenge_std_10

theorem challenge_std_11 (a b : Nat) (h : 5 ∣ a + 2 * b) (k : 5 ∣ b + 4 * a) : 5 ∣ a := by
  omega
#print axioms challenge_std_11

theorem challenge_std_12 : (7 ^ 1001 + 3 ^ 1001 : Nat) % 100 = 10 := by
  grind
#print axioms challenge_std_12

theorem challenge_std_13 (m : Int) : ∃ t : Int, 7 * t - 4 = 14 * m + 17 := by
  refine ⟨2 * m + 3, ?_⟩
  all_goals omega
#print axioms challenge_std_13

theorem challenge_std_14 (n : Nat) : 3 ∣ n ∨ 3 ∣ (n + 1) ∨ 3 ∣ (n + 2) := by
  omega
#print axioms challenge_std_14

theorem challenge_std_15 (a b : Nat) (h : 5 * a + 8 * b = 80) (ha : 0 < a) (hb : 0 < b) : a * b = 40 := by
  have hsol : a = 8 ∧ b = 5 := by omega
  rw [hsol.1, hsol.2] <;> decide
#print axioms challenge_std_15

theorem challenge_std_16 (u v : Int) (hu : u ≤ v) (hv : v ≤ u + 1) (h : u + v = -15) : u ^ 2 + v ^ 2 = 113 := by
  grind
#print axioms challenge_std_16

theorem challenge_std_17 (x y : Nat) (hx : 0 < x) (hy : 0 < y) (h : x * y = 91) : x + y = 20 ∨ x + y = 92 := by
  have checkPair : ∀ x y : Nat, x * y = 91 → x ≤ y → (x + y = 20 ∨ x + y = 92) := by
    intro x y hp hle
    have hsq : x*x ≤ 91 := hp ▸ Nat.mul_le_mul_left x hle
    have hb : x < 10 := by
      apply Nat.lt_of_not_le
      intro hbad
      have := Nat.mul_le_mul hbad hbad
      omega
    have hx : x ≠ 0 := by intro hz; rw [hz, Nat.zero_mul] at hp; contradiction
    have ht : ∀ i : Nat, i < 10 → i ∣ 91 → (i + 91 / i = 20 ∨ i + 91 / i = 92) := by decide
    have hv := ht x hb (hp ▸ Nat.dvd_mul_right x y)
    rw [← hp, Nat.mul_div_cancel_left _ (by omega)] at hv
    exact hv
  rcases Nat.le_total x y with hle | hle
  · exact checkPair x y h hle
  · rw [Nat.add_comm x y]
    exact checkPair y x (by rw [Nat.mul_comm, h]) hle
#print axioms challenge_std_17

theorem challenge_std_18 (z : Int) : 30 ∣ z ^ 5 - z := by
  have hpow (x : Int) (k : Nat) : x ^ k % 30 = (x % 30) ^ k % 30 := by
    induction k with
    | zero => simp only [Int.pow_zero]
    | succ k ih =>
      rw [Int.pow_succ, Int.mul_emod, ih, Int.pow_succ,
          Int.mul_emod ((x % 30) ^ k) (x % 30), Int.emod_emod]
  have htab : ∀ j0 : Nat, j0 < 30 → (((j0 : Int) ^ 5) % 30) = (j0 : Int) := by decide
  have hrow := htab (z % 30).toNat (by omega)
  rw [Int.toNat_of_nonneg (show 0 ≤ z % 30 by omega)] at hrow
  have hres : ((z ^ 5) : Int) % 30 = (z : Int) % 30 := by
    rw [hpow z 5]
    exact hrow
  omega
#print axioms challenge_std_18

theorem challenge_std_19 (n : Nat) : Nat.gcd (n ^ 2 + n + 1) (n + 1) = 1 := by
  have hdiv := Nat.gcd_dvd (n ^ 2 + n + 1) (n + 1)
  have hd := Nat.dvd_sub hdiv.1 (Nat.dvd_mul_left_of_dvd hdiv.2 (n))
  have hp : (n ^ 2 + n + 1) = (n) * (n + 1) + 1 := by grind
  rw [show (n ^ 2 + n + 1) - (n) * (n + 1) = 1 by omega] at hd
  exact Nat.eq_one_of_dvd_one hd
#print axioms challenge_std_19

theorem challenge_std_20 (a b : Nat) (ha : 0 < a) (hb : b < a) (h : Nat.lcm a b = a) (k : a ≤ 2 * b) : a = 2 * b := by
  have hd := Nat.lcm_eq_left_iff_dvd.mp h
  have hzero := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub (Nat.dvd_mul_left b 2) hd) (by omega)
  omega
#print axioms challenge_std_20

theorem challenge_std_21 (p q : Int) (h : p ^ 2 + q ^ 2 = 2026) : (p - q) % 2 = 0 := by
  have hpow (x : Int) (k : Nat) : x ^ k % 2 = (x % 2) ^ k % 2 := by
    induction k with
    | zero => simp only [Int.pow_zero]
    | succ k ih =>
      rw [Int.pow_succ, Int.mul_emod, ih, Int.pow_succ,
          Int.mul_emod ((x % 2) ^ k) (x % 2), Int.emod_emod]
  have hred0 (x : Int) : x ^ 2 % 2 = x % 2 := by
    have ht : ∀ i : Nat, i < 2 → (i : Int) ^ 2 % 2 = (i : Int) := by decide
    have hr := ht (x % 2).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at hr
    rw [hpow]
    exact hr
  have hterm0_0 := hred0 p
  have hterm0_1 := hred0 q
  omega
#print axioms challenge_std_21

theorem challenge_std_22 (n : Nat) (h : 2 ≤ n) : n ^ 2 ≤ 2 ^ n ∨ n = 3 := by
  have ht (i : Nat) : (i+4)^2 ≤ 2^(i+4) := by
    induction i with
    | zero => decide
    | succ i ih =>
      have he : (i+4).succ^2 + (i ^ 2 + 6 * i + 7) = 2*(i+4)^2 := by rw [Nat.succ_eq_add_one]; grind
      rw [show i.succ+4 = (i+4).succ by omega, Nat.pow_succ 2, Nat.mul_comm _ 2]
      omega
  by_cases hsmall : n < 4
  · have htab : ∀ j : Nat, j < 4 → 0 ≤ j → j ^ 2 ≤ 2 ^ j ∨ j = 3 := by decide
    exact htab n hsmall (by omega)
  left
  have hbig := ht (n-4)
  rw [show n-4+4 = n by omega] at hbig
  exact hbig
#print axioms challenge_std_22

theorem challenge_std_23 (m n : Nat) (h : Nat.gcd m n = 1) (d : m ∣ n ^ 2) : m = 1 := by
  exact ((Nat.coprime_iff_gcd_eq_one.mpr h).pow_right 2).eq_one_of_dvd d
#print axioms challenge_std_23

theorem challenge_std_24 (n : Nat) : ∃ k : Nat, n < k ∧ k ≤ n + 12 ∧ k % 4 = 3 ∧ k % 3 = 1 := by
  refine ⟨12 * ((n + 5) / 12) + 7, ?_⟩
  omega
#print axioms challenge_std_24


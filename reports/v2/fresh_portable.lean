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

theorem fresh_portable_13 (x y : Int) (hp : x * y = -36) (hs : x + y = 5) : (x - y) ^ 2 = 169 := by
  grind
#print axioms fresh_portable_13


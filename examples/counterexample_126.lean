import Std

set_option autoImplicit false

-- The minimality premise keeps x fixed. At x = 37 it forces b = 1480.
theorem refute_numbertheory_126 :
    ¬ (∀ (x a : Nat), (0 < x ∧ 0 < a) →
       Nat.gcd a 40 = x + 3 → Nat.lcm a 40 = x * (x + 3) →
       (∀ b : Nat, 0 < b → Nat.gcd b 40 = x + 3 ∧ Nat.lcm b 40 = x * (x + 3) → a ≤ b) →
       a = 8) := by
  intro claim
  have minimal : ∀ b : Nat, 0 < b →
      Nat.gcd b 40 = 37 + 3 ∧ Nat.lcm b 40 = 37 * (37 + 3) → 1480 ≤ b := by
    intro b _ hb
    have hp := Nat.gcd_mul_lcm b 40
    rw [hb.1, hb.2] at hp
    omega
  have h : 1480 = 8 := claim 37 1480 (by decide) (by decide) (by decide) minimal
  contradiction

#print axioms refute_numbertheory_126

import Std

set_option autoImplicit false

theorem odd_mod_four (n : Nat) (h : n % 2 = 1) : (2 * n + 1) % 4 = 3 := by
  omega

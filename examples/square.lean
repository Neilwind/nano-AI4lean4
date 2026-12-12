import Std

set_option autoImplicit false

theorem double_check (x y : Nat) : (x + y)^2 = x^2 + 2*x*y + y^2 := by
  grind

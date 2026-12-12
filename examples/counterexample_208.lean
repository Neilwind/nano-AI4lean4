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

theorem refute_algebra_208 :
    ¬ (Real.sqrt 1000000 - 1000000^(1/3) = 900) := by
  norm_num

#print axioms refute_algebra_208

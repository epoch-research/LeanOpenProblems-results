import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Real.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace TuranLower

open scoped Classical in
/-- Real-valued indicator of a proposition. -/
noncomputable def bit (P : Prop) : ℝ := if P then 1 else 0

theorem bit_and (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  classical by_cases hp : P <;> by_cases hq : Q <;> simp [bit, hp, hq]

end TuranLower

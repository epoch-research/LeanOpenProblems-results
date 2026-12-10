import Submission.E571.LowerField
import Submission.E571.LowerTransfer

/-! # The algebraic lower bound for Erdős 571

Over a fixed prime field we obtain one polynomial identity for all disjoint small
systems of copies. Grid specialization yields dense graphs excluding one fixed large
power. Averaging over induced subgraphs transfers the bound to every large order.
-/

namespace E571
open SimpleGraph Filter

/-- The free vertex and edge counts alone suffice for the algebraic lower bound. -/
theorem algebraic_lower_bound_of_counts (R : Rooted) (ha : 0 < R.a) (hab : R.a ≤ R.b) :
    ∃ t : ℕ, 2 ≤ t ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - (R.a : ℝ) / R.b) ≤ extremalNumber n (R.power t).graph := by
  obtain ⟨p, hp, t, ht, hfield⟩ := Lower.field_orders R ha hab
  exact ⟨t, ht, Lower.all_orders _ hp.one_lt (ha.trans_le hab) hab hfield⟩

set_option linter.unusedVariables false in
/-- Rooted-power interface for the Erdős 571 singleton construction. Connectivity is
retained as a named argument for callers; density transfer does not require it. -/
theorem algebraic_lower_bound (R : Rooted) (ha : 0 < R.a) (hab : R.a ≤ R.b)
    (hconn : ∀ t : ℕ, 2 ≤ t → (R.power t).graph.Connected) :
    ∃ t : ℕ, 2 ≤ t ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - (R.a : ℝ) / R.b) ≤ extremalNumber n (R.power t).graph :=
  algebraic_lower_bound_of_counts R ha hab

end E571

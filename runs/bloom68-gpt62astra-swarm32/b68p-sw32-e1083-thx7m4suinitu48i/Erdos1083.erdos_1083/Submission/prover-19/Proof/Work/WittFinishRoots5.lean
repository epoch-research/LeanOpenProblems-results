import Submission.Proof.Work.SurplusRoot4
import Submission.Proof.Work.WittFinish5

/-! Bind the checked surplus-Witt chart cover to the nonsingular root callback. -/
namespace Erdos1083.WittFinish5

/-- The nonsingular input to the bare Witt step, on the unmodified parent flags.
The same degree budget and 32 chart slots work before the parent is supplied. -/
theorem nonsingularRoots18 {a b : ℕ} (ha : 2 ≤ a) (_hab : a ≤ b) : NonsingularRoots a b :=
  ⟨SurplusColumns.degreeBudget a b, 32,
    fun i hr ↦ SurplusRoot4.nonsingular_covered ha i (Submodule.finrank_eq_zero.mp hr)⟩

end Erdos1083.WittFinish5

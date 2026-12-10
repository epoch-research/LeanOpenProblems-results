import Submission.Proof.CapCatch13
import Submission.Proof.RootFinal26

/-!
# Conditional join of a captured local row and the host upper estimate

Both inputs on `Origin13` are hypotheses: `StructuredCap` controls receipts and
`Catches` must produce them on every hot local row. No dependence on either
statement declared with `sorry` in `Submission.Spec` enters the proof.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.TheJoin26
open Real

/-- The original Jacobsthal conclusion, conditional only on the structured
local estimate and the hot-row capture with constants independent of row length. -/
theorem of_receipts {b δ κ : ℝ} (hb : 4 < b * (log 2 + 1 / 2))
    (hδ : 0 < δ) (hκ : 0 < κ)
    (cap : Origin13.StructuredCap) (hit : Origin13.Catches b δ κ) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (Erdos970.packedJacobsthalFunction k : ℝ) ≤ C * k ^ 2 :=
  RootScale26.endpoint_of_local hb
    (Origin13.local_bound b δ κ (RootScale26.reserve hb).1.le hδ hκ cap hit)

/-- Quantifiers suitable for selecting the capture constants after the global threshold. -/
theorem from_choices (cap : Origin13.StructuredCap)
    (hit : ∃ b δ κ : ℝ, 4 < b * (log 2 + 1 / 2) ∧ 0 < δ ∧ 0 < κ ∧ Origin13.Catches b δ κ) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (Erdos970.packedJacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  obtain ⟨_, _, _, hb, hδ, hκ, hh⟩ := hit
  exact of_receipts hb hδ hκ cap hh

end Erdos970.TheJoin26

import Submission.Proof.W18.OuterRows
import Submission.Proof.W14.Compact
import Submission.Proof.W31.Ordinary

/-! # A uniform supply of true micro-rows for every signed cover -/

namespace Budget18

/-- The tolerance coefficient is uniform in the slab exponent (and the signed origin). -/
theorem cover_rows {C₀ ε : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε) :
    ∃ C > (0:ℝ), OuterRows C₀ ε C :=
  cover_rows_of_scales Pass31.Macro14.markov_scales Pass31.ordinaryMain_lower hC₀ hε

end Budget18

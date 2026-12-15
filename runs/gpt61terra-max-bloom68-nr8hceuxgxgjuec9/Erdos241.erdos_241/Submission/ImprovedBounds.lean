import Submission.BoseNinetyLowerBound
import Submission.B3Upper4Limit

/-!
# Unconditional bounds for Erdős problem 241

These bounds use the definition of `Erdos241.f`, but neither admitted
conjecture declaration. They do not establish the conjectured limit.
-/

open Filter

namespace Erdos241ImprovedBounds

/-- Unconditional bounds on the normalization of the conjecture. -/
theorem triple_limit_bounds :
    (9 / 10 : ℝ) ≤ Filter.liminf BoseResults.tripleRatio atTop ∧
    (1 : ℝ) ≤ Filter.limsup BoseResults.tripleRatio atTop ∧
    Filter.limsup BoseResults.tripleRatio atTop ≤ (4 : ℝ)^((1 : ℝ) / 3) := by
  constructor
  · exact BoseNinetyLowerBound.triple_liminf_ge_nine_tenths
  · exact ⟨BoseResults.triple_limit_bounds.2.1,
      B3Upper4.limsup_boseResults_tripleRatio_le⟩

#print axioms triple_limit_bounds

end Erdos241ImprovedBounds

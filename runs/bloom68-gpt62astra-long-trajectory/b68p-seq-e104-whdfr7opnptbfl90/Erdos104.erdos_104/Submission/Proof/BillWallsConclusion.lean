import Submission.Proof.BillWallsJoined
import Submission.Proof.Localize

/-! # Subquadratic count of distinct three-rich unit circles

The cutting equivalence reduces failure of the little-o estimate to dense
collapsing templates. `Seed.no_dense_templates` excludes those templates
by comparing the seed upper bound with the first-jet wall lower bound.
-/
namespace BillWalls
open Filter

/-- Three-rich unit circles in the plane: the maximum count is `o(n²)`. -/
theorem unit_circle_count_isLittleO :
    (fun n : ℕ ↦ (Audit104.Counting.maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n:ℝ)^2) :=
  Audit104.Localize.erdos104_iff_exclusion.mpr Seed.no_dense_templates

end BillWalls

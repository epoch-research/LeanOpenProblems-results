import Submission.Covers
import Submission.Layers

/-!
# A divergent bipartization profile forcing four colors

The profile is a natural-number step function. Its thresholds majorize the finite
branching certificates at each of the scales used by the expanding-layer argument.
-/

namespace Erdos74Proof

open Filter SimpleGraph

universe u

/-- The integer-valued counter-profile. -/
noncomputable def counterProfile : ℕ → ℕ :=
  stepProfile (fun j => certBound (coverScale j) j)

theorem counterProfile_tendsto : Tendsto counterProfile atTop atTop :=
  stepProfile_tendsto _

/-- The hereditary counter-profile gives all the short-walk covers, hence four colors. -/
theorem colorable_four_of_counterProfile {V : Type u} (G : SimpleGraph V)
    (h : HasBound G counterProfile) : G.Colorable 4 := by
  apply colorable_four_of_small_covers G
  intro j
  apply short_cover_of_bound G counterProfile (coverScale j) j h
  intro n hn
  exact stepProfile_certificate_bound (fun k => certBound (coverScale k) k) n j hn

end Erdos74Proof

import Submission.ColorFactor20
import Submission.MeasWrapper24

namespace HN
open MeasureTheory SimpleGraph

/-- If the Euclidean plane were five-colorable, it would admit a Borel coloring
with almost surely distinct endpoint colors along each fixed unit displacement. -/
theorem ae_coloring_of_chromatic_le (hχ : (UnitDistancePlaneGraph Set.univ).chromaticNumber ≤ 5) :
    ∃ c : ℂ → Fin 5, Measurable c ∧ ∀ v : ℂ, ‖v‖ = 1 → ∀ᵐ z ∂volume, c z ≠ c (z + v) :=
  ae_coloring_of_chromatic_le_of_partition hχ (fun _ D => D.continuous_partition)

end HN
#print axioms HN.ae_coloring_of_chromatic_le

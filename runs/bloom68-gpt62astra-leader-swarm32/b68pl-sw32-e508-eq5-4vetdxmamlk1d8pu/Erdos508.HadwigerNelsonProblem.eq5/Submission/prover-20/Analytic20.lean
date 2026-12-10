import Submission.MeasWrapper24
import Submission.ColorFactor20

/-! # An arbitrary proper five-coloring yields an a.e. measurable coloring -/
namespace HN
open MeasureTheory SimpleGraph

/-- All unit shifts are avoided almost everywhere, for a single measurable coloring. -/
theorem ae_coloring_of_chromatic_le_five
    (hχ : (UnitDistancePlaneGraph Set.univ).chromaticNumber ≤ 5) :
    ∃ c : ℂ → Fin 5, Measurable c ∧ ∀ v : ℂ, ‖v‖=1 → ∀ᵐ z ∂volume, c z ≠ c (z+v) := by
  exact ae_coloring_of_chromatic_le_of_partition hχ (fun μ D => D.continuous_partition)

end HN
#print axioms HN.ae_coloring_of_chromatic_le_five

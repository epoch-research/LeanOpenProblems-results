import Submission.Reg29.OpenOfMeasurable
import Submission.Orbit20SplitMasks
import Submission.Radial1Nugget

/-! Compose the actual HN coloring-to-masks and masks-to-open theorems. -/

open Set Function

namespace Reg29

/-- An ordinary proper five-coloring of the plane gives five pairwise disjoint
open sets with dense union, each of which avoids unit distance. No measurability
of the input coloring is required. -/
theorem open_of_proper (c : ℂ → Fin 5)
    (hc : ∀ x y : ℂ, dist x y = 1 → c x ≠ c y) :
    ∃ O : Fin 5 → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧ Pairwise (Disjoint on O) ∧
      ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1 :=
  open_of_measurable (Orbit20.conullMasks_of_radialNugget c hc Radial1.radial_nugget)

end Reg29

#print axioms Reg29.open_of_proper

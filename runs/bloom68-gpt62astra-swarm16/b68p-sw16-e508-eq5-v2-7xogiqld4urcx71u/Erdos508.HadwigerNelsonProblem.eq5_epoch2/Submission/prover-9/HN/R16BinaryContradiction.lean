import Submission.HN.HNMaskBoundary
import Submission.HN.HN3.Envelope
import Submission.HN.HNTemp.OpenMaskImpossible

/-! # An exact binary rim is impossible for a proper measurable five-coloring

All displacements are measured about the given center `x`. We first use properness on the
conull part of the actual mixed sums. H9 then rules out a positive-measure mixed boundary,
so the open envelopes and their repaired coloring meet the hypotheses of the ribbon obstruction.
-/

namespace R16Mask
open MeasureTheory

/-- There is no exact binary mask of two distinct hues for this coloring. -/
theorem BinaryRim.false_of_proper [MeasurableSpace Circle] [BorelSpace Circle]
    {μ : Measure Circle} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {g : Bool → Circle → ℝ} {c : ℂ → Fin 5} {hue : Bool → Fin 5} {x : ℂ} {b : Circle → Bool}
    (H : BinaryRim μ g c hue x b) (hinj : Function.Injective hue)
    (hc : AEMeasurable c volume) (hp : ∀ z w : ℂ, ‖z - w‖ = 1 → c z ≠ c w) : False := by
  obtain ⟨N, hN, d₀, hp₀⟩ := HN3.exists_initial_conull H hinj hc hp
  have hnull := HNMaskBoundary.null_circle μ H.measurable H.flip hN d₀ hp₀
  obtain ⟨U, V, hU, hV, hu, hv, hdis, hdense, hboundary, hswap, d, hd, hdp⟩ :=
    HN3.exists_envelope H hinj hc hp hnull
  exact HNRibbon.open_mask_impossible hU hV hu hv hdis hdense hboundary hswap hd hdp

end R16Mask

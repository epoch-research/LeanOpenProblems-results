import Submission.HN3.Envelope
import Submission.HNMaskBoundary
import Submission.HNTemp.OpenMaskImpossible

/-! # A measurable proper five-coloring has no binary rim

All three steps concern the same mask and coloring: H9 excludes positive shared
support measure, open sign representatives yield an everywhere proper open shell,
and the ribbon contradiction applies to that shell.
-/

namespace HN3
open MeasureTheory

theorem no_binary_rim [MeasurableSpace Circle] [BorelSpace Circle]
    {μ : Measure Circle} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {g : Bool → Circle → ℝ} {c : ℂ → Fin 5} {hue : Bool → Fin 5} {x : ℂ} {b : Circle → Bool}
    (H : R16Mask.BinaryRim μ g c hue x b) (hinj : Function.Injective hue)
    (hc : AEMeasurable c volume) (hp : ∀ z w : ℂ, ‖z - w‖ = 1 → c z ≠ c w) : False := by
  obtain ⟨N, hN, d, hd⟩ := exists_initial_conull H hinj hc hp
  have hnull := HNMaskBoundary.null_circle μ H.measurable H.flip hN d hd
  obtain ⟨U,V,hU,hV,hu,hv,hdis,hden,hK,hswap,d,hdm,hdp⟩ := exists_envelope H hinj hc hp hnull
  exact HNRibbon.open_mask_impossible hU hV hu hv hdis hden hK hswap hdm hdp

end HN3

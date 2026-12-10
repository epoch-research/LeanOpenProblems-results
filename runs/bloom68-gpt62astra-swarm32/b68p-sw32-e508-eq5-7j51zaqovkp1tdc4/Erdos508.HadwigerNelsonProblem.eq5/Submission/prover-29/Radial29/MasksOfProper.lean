import Submission.Radial29.Radial1Nugget
import Submission.Radial29.OrbitalMasks18

/-! # Conull independent masks from an arbitrary proper five-coloring of the plane -/

namespace Reg29

/-- The original coloring need not be measurable. The invariant orbit law has continuous
hue coefficients away from the origin, which is enough to construct the Borel masks. -/
theorem masks_of_proper (c : ℂ → Fin 5) (hc : ∀ x y, dist x y = 1 → c x ≠ c y) :
    ColorCov23.HasConullMasks (Fin 5) := by
  let L := Orbit18.lawOfProper c hc
  apply Orbit18.conullMasks_of_proper c hc
  change L.OffDiagRegular
  intro v hv
  let π : Radial1.Rep ℂ L.H := ⟨fun z => (L.T z).toLinearIsometry, L.T_zero, L.T_add⟩
  obtain ⟨F, hF, h⟩ := Radial1.continuous_radial_off_zero π L.R L.R_T v hv
  exact ⟨F ∘ (norm : ℂ → ℝ), hF.comp continuous_norm, h⟩

end Reg29

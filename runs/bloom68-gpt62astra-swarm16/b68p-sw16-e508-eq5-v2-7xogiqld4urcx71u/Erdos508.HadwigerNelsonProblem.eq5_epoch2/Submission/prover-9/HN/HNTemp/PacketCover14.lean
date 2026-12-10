import Submission.HN.HNOpenTriangle
import Submission.HN.HNTemp.Virtual15
import Submission.HN.HNTemp.RibbonDomain

/-! # Measurable colorings and packets in a rotated frame

Pull the coloring back by the same rotation as the domain. Rotation preserves
volume and distances, so triangle rigidity supplies the hue cover required by
`RibbonPacket.false_of_cover`. No invariance of the coloring is assumed.
-/

namespace HN15
open HNRibbon MeasureTheory Set

/-- Internal unit-edge properness pulls back to every unit frame. -/
theorem UnitProperOn.inFrame {c : ℂ → Fin 3} {E : Set ℂ} (hp : UnitProperOn c E) (b : Circle) :
    UnitProperOn (fun z => c ((b : ℂ) * z)) (HNRibbon.inFrame b E) := by
  intro x y hx hy hxy
  exact hp hx hy ((dist_rotate b x y).trans hxy)

/-- Cover the entire framed triangle locus by open hues of the pulled-back coloring. -/
theorem triLocus_cover_inFrame (b : Circle) {E : Set ℂ} (hE : IsOpen E) {c : ℂ → Fin 3}
    (hc : AEMeasurable c volume) (hp : UnitProperOn c E) :
    TriLocus (inFrame b E) ⊆ ⋃ i, hueOpen (fun z => c ((b : ℂ) * z)) (inFrame b E) i :=
  HNOpenTriangle.triLocus_cover (isOpen_inFrame b hE)
    (hc.comp_quasiMeasurePreserving (rotation b).measurePreserving.quasiMeasurePreserving)
    (hp.inFrame b)

/-- A packet in any unit frame rules out the original measurable proper three-coloring. -/
theorem RibbonPacket.false_inFrame {b : Circle} {E : Set ℂ} {lo : ℝ} {hi : ℕ → ℝ}
    {A B : ℕ → Fin 6 → ℝ → ℂ} (Z : RibbonPacket (inFrame b E) lo hi A B)
    (hE : IsOpen E) {c : ℂ → Fin 3} (hc : AEMeasurable c volume) (hp : UnitProperOn c E) : False :=
  Z.false_of_cover (isOpen_inFrame b hE) (hp.inFrame b) (triLocus_cover_inFrame b hE hc hp)

/-- Recenter a left angular gap at its endpoint, in the coordinates of `exists_framed_wings`. -/
theorem LeftGap.exists_wide {b : Circle} {U : Set Circle} (h : LeftGap b U) :
    ∃ w > (0 : ℝ), ∀ t ∈ Ioo (-w) 0, b * Circle.exp t ∈ U := by
  obtain ⟨a, s, rfl, has, hI⟩ := h
  refine ⟨s - a, sub_pos.mpr has, ?_⟩
  rintro t ⟨hlo, hhi⟩
  rw [← Circle.exp_add]
  exact hI (show s + t ∈ Ioo a s from ⟨by linarith, by linarith⟩)

end HN15

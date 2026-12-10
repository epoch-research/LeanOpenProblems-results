import Submission.HNRadial.RadialZero
import Submission.HNRadial.ContinuousVectors

/-! # The continuous part gives every off-origin radial matrix coefficient

The acting group is the additive complex plane. No continuity or measurability of the
original translation representation is assumed. At displacement zero the singular
component may contribute its squared norm, so `d ≠ 0` is essential.
-/
noncomputable section
namespace PlaneTranslations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (T : Rep H)

/-- The singular part of a rotation-fixed vector has zero self-coefficient at every
nonzero planar displacement. -/
theorem Rep.singular_coeff_zero {v : H} (hv : T.RotFixed v) {d : ℂ} (hd : d ≠ 0) :
    let s := v - (T.contSub id).toSubmodule.starProjection v
    inner ℝ (T.U d s) s = 0 := by
  let s := v - (T.contSub id).toSubmodule.starProjection v
  have hs : T.RotFixed s := T.rotFixed_singular hv
  let L : RadialAction.Rep H := {
    U := fun t => T.U (t : ℂ)
    zero := fun w => by simpa only [Complex.ofReal_zero] using T.zero_apply w
    add := fun a b w => by simpa only [Complex.ofReal_add] using T.add_apply (a : ℂ) (b : ℂ) w }
  have hline (t : ℝ) : inner ℝ (L.U t s) s = T.coeff s |t| := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using T.radial hs (t : ℂ)
  exact (T.radial hs d).trans (HN508Lift.radial_zero L s (fun z => T.U z s) (T.coeff s)
    (T.gram_radial hs) hline (T.horizontal_singular hv) (norm_pos_iff.mpr hd))

/-- Away from the origin the original coefficient is exactly the coefficient of the
orthogonal projection onto vectors with continuous plane-translation orbit. -/
theorem Rep.coeff_eq_continuousPart {v : H} (hv : T.RotFixed v) {d : ℂ} (hd : d ≠ 0) :
    let P := (T.contSub id).toSubmodule.starProjection
    inner ℝ (T.U d v) v = inner ℝ (T.U d (P v)) (P v) := by
  rw [T.coeff_split v d, T.singular_coeff_zero hv hd, zero_add]

#print axioms Rep.singular_coeff_zero
#print axioms Rep.coeff_eq_continuousPart
end PlaneTranslations

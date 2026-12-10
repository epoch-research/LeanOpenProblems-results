import Submission.HN.HN12.AngularCore
import Submission.HN.HNTemp.PolyAverage
import Submission.HN.HNTemp.AltPolynomial

open HNLocalIntegral
noncomputable section
namespace HNTemp.Motion
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (M : Motion E)

theorem lineSingular_kernel_eq_zero (hl : ∀ a : ℂ, a ≠ 0 → M.lineSpace a = ⊥)
    {f : E} (hr : M.RotationFixed f) {z : ℂ} (hz : z ≠ 0) : M.kernel f z = 0 := by
  have hs : ∀ t : ℝ, weight.val t ≠ 0 → |t| ≤ 1 := by
    intro t ht
    have h := weight_tsupport_subset (subset_tsupport weight ht)
    exact abs_le.mpr ⟨h.1.le, h.2.le⟩
  exact HNAngular12.kernel_vanish_local HNAltPolynomial.exists_altPolynomial B weight
    weight_nonneg B_weight_pos (fun {a b} h => B_mono h) hs
    (HNAngular12.weight_product_local _ weight.hasCompactSupport weight.exists_bound hs)
    M.U M.U_add M.U_zero f (fun e => M.kernel_eq_of_norm_eq hr e)
    (fun P hp => ⟨M.weightedInner weight (fun t => P.eval (t:ℂ)) f f,
      fun t => M.weightedInner_apply .., M.B_weightedInner_poly hl P hp weight weight_continuous f f⟩) hz

/-- The key radial theorem for the arbitrary-to-measurable coloring transfer. -/
theorem kernel_globalProj_eq_of_ne_zero {f : E} (hr : M.RotationFixed f) {z : ℂ} (hz : z ≠ 0) :
    M.kernel (M.globalProj f) z = M.kernel f z := by
  obtain ⟨_, _, split, hfix, _, hline⟩ := M.radial_kernel_reduction hr
  have hv := (M.singularMotion hr).lineSingular_kernel_eq_zero hline hfix hz
  rw [split z, hv, add_zero]

end HNTemp.Motion

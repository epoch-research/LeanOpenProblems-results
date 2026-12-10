import Submission.Regular.Basic
import Submission.Regular.RimJacobian

/-! # A circular step with an absolutely continuous two-step law -/

namespace Erdos508.Regular

open MeasureTheory Set Filter Topology
open scoped Real ENNReal

noncomputable section

private abbrev Phase := AddCircle (2 * π)
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private def stepPoint (a : Phase) : ℂ := AddCircle.homeomorphCircle' a

private theorem continuous_stepPoint : Continuous stepPoint :=
  continuous_subtype_val.comp AddCircle.homeomorphCircle'.continuous

/-- The pushforward of *normalized* angular Haar measure. -/
private def stepLaw : Measure ℂ :=
  Measure.map stepPoint AddCircle.haarAddCircle

private theorem stepLaw_prob : IsProbabilityMeasure stepLaw :=
  Measure.isProbabilityMeasure_map continuous_stepPoint.measurable.aemeasurable

private theorem stepLaw_neg : Measure.map (fun z : ℂ => -z) stepLaw = stepLaw := by
  have h : (fun z : ℂ => -z) ∘ stepPoint = stepPoint ∘ ((π : Phase) + ·) := by
    have shift (a : Real.Angle) : -(a.toCircle : ℂ) = (((π : Real.Angle) + a).toCircle : ℂ) := by
      rw [Real.Angle.toCircle_add, Circle.coe_mul, Real.Angle.toCircle_coe, Circle.coe_exp,
        Complex.exp_pi_mul_I, neg_one_mul]
    exact funext fun a => shift a
  rw [stepLaw, Measure.map_map measurable_neg continuous_stepPoint.measurable, h,
    ← Measure.map_map continuous_stepPoint.measurable (measurable_const_add _),
    map_add_left_eq_self]

private theorem stepLaw_unit : ∀ᵐ z ∂stepLaw, ‖z‖ = 1 := by
  apply (ae_map_iff continuous_stepPoint.measurable.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).2
  exact ae_of_all _ fun a => Circle.norm_coe (AddCircle.homeomorphCircle' a)

private theorem stepLaw_support (z : ℂ) (hz : ‖z‖ = 1) (U : Set ℂ) (hU : U ∈ 𝓝 z) :
    stepLaw U ≠ 0 := by
  let u : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  let a := AddCircle.homeomorphCircle'.symm u
  have ha : stepPoint a = z :=
    congrArg ((↑) : Circle → ℂ) (AddCircle.homeomorphCircle'.apply_symm_apply u)
  have hpre : stepPoint ⁻¹' U ∈ 𝓝 a :=
    continuous_stepPoint.continuousAt.preimage_mem_nhds (ha ▸ hU)
  exact ((AddCircle.haarAddCircle.measure_pos_of_mem_nhds hpre).trans_le
    (Measure.le_map_apply continuous_stepPoint.measurable.aemeasurable U)).ne'

private theorem stepLaw_two_ac :
    (Measure.map (fun p : ℂ × ℂ => p.1 + p.2) (stepLaw.prod stepLaw)) ≪ volume := by
  let q : ℝ → Phase := (↑)
  let ν : Measure ℝ := volume.restrict (Ioc 0 (0 + 2 * π))
  have mq : MeasurePreserving q ν volume := AddCircle.measurePreserving_mk (2 * π) 0
  -- On a period, unnormalized angular measure is the image of Lebesgue measure.
  -- Normalizing does not change its null sets.
  have ha : (AddCircle.haarAddCircle : Measure Phase) ≪ volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
  have hlaw : stepLaw ≪ Measure.map (stepPoint ∘ q) ν := by
    rw [← Measure.map_map continuous_stepPoint.measurable mq.measurable, mq.map_eq]
    exact ha.map continuous_stepPoint.measurable
  have hm := continuous_stepPoint.measurable.comp mq.measurable
  have mplus : Measurable (fun p : ℂ × ℂ => p.1 + p.2) := measurable_fst.add measurable_snd
  refine ((hlaw.prod hlaw).map mplus).trans ?_
  rw [Measure.map_prod_map _ _ hm hm, Measure.map_map mplus (hm.prodMap hm)]
  exact (RimConstruction.angleSum_nonsingular.mono_left (Measure.absolutelyContinuous_restrict.prod
    Measure.absolutelyContinuous_restrict)).absolutelyContinuous

/-- Normalized angular measure supplies a symmetric, full-support unit step
whose sum with an independent copy is absolutely continuous. -/
theorem rim_nonempty : Nonempty Rim :=
  ⟨{ law := stepLaw
     prob := stepLaw_prob
     neg := stepLaw_neg
     unit_ae := stepLaw_unit
     support_unit := stepLaw_support
     two_ac := stepLaw_two_ac }⟩

end

end Erdos508.Regular

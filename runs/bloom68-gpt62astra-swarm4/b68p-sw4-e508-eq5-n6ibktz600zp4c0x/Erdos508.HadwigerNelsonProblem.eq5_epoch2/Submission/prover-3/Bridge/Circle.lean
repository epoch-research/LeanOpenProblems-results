import Submission.Bridge.Defs

namespace HNBridge

open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology

noncomputable section

namespace CircleLaw

private abbrev Θ := AddCircle (2 * π)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private abbrev haar : Measure Θ := AddCircle.haarAddCircle

private def step (t : Θ) : ℂ := AddCircle.homeomorphCircle' t

private theorem continuous_step : Continuous step :=
  AddCircle.homeomorphCircle'.continuous.subtype_val

private def law : Measure ℂ := haar.map step

private theorem prob_law : IsProbabilityMeasure law :=
  Measure.isProbabilityMeasure_map continuous_step.measurable.aemeasurable

private theorem neg_law : MeasurePreserving (fun z : ℂ ↦ -z) law law := by
  have h : (fun z : ℂ ↦ -z) ∘ step = step ∘ (fun t : Θ ↦ (π : Θ) + t) := by
    have aux (a : Real.Angle) : -(a.toCircle : ℂ) =
        (((π : Real.Angle) + a).toCircle : ℂ) := by
      simp [Real.Angle.toCircle_add, Complex.exp_pi_mul_I]
    exact funext fun t ↦ aux t
  refine ⟨measurable_neg, ?_⟩
  unfold law
  rw [Measure.map_map measurable_neg continuous_step.measurable, h,
    ← Measure.map_map continuous_step.measurable (measurable_const_add (π : Θ)),
    (measurePreserving_add_left haar (π : Θ)).map_eq]

private theorem unit_law : ∀ᵐ z ∂law, ‖z‖ = 1 := by
  apply (ae_map_iff continuous_step.measurable.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)).2
  exact ae_of_all _ fun t ↦ Circle.norm_coe _

private theorem support_law (z : ℂ) (hz : ‖z‖ = 1) : z ∈ law.support := by
  let w : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨t, ht⟩ := AddCircle.homeomorphCircle'.surjective w
  have htz : step t = z := congrArg (fun c : Circle ↦ (c : ℂ)) ht
  rw [Measure.support_eq_forall_isOpen]
  intro U hzU hU
  rw [law, Measure.map_apply continuous_step.measurable hU.measurableSet]
  exact (hU.preimage continuous_step).measure_pos haar ⟨t, show step t ∈ U by rwa [htz]⟩

private abbrev Plane := ℝ × ℝ

/-- Off its critical set a strictly differentiable map has a local lower
bound on volume expansion. Thus, if the critical set is null, so is the
preimage of every null set. -/
private theorem quasi_of_det {f : Plane → Plane} {D : Plane → Plane →L[ℝ] Plane}
    (hd : ∀ p, HasStrictFDerivAt f (D p) p) (hne : ∀ᵐ p, (D p).det ≠ 0) :
    Measure.QuasiMeasurePreserving f volume volume := by
  have hm : Measurable f :=
    (continuous_iff_continuousAt.mpr fun p ↦ (hd p).continuousAt).measurable
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun {B} hB hB₀ ↦ ?_⟩
  rw [Measure.map_apply hm hB, measure_eq_zero_iff_ae_notMem]
  let S : Set Plane := {p | f p ∈ B ∧ (D p).det ≠ 0}
  have hS : Sᶜ ∈ ae (volume : Measure Plane) := by
    apply (HereditarilyLindelofSpace.isLindelof S).compl_mem_sets_of_nhdsWithin
    intro p hp
    have hpos : 0 < ENNReal.ofReal |(D p).det| := ENNReal.ofReal_pos.mpr (abs_pos.mpr hp.2)
    obtain ⟨m, hm₀, hmD⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
    obtain ⟨δ, hδ, hδpos⟩ :=
      ((mul_le_addHaar_image_of_lt_det volume (D p) hmD).and self_mem_nhdsWithin).exists
    obtain ⟨U, hU, hApprox⟩ := (hd p).approximates_deriv_on_nhds (Or.inr hδpos)
    refine ⟨S ∩ U, inter_mem_nhdsWithin S hU, compl_mem_ae_iff.mpr ?_⟩
    have hi : volume (f '' (S ∩ U)) = 0 :=
      measure_mono_null (by rintro _ ⟨q, hq, rfl⟩; exact hq.1.1) hB₀
    have hmul := hδ (S ∩ U) f (hApprox.mono_set inter_subset_right)
    rw [hi, nonpos_iff_eq_zero, mul_eq_zero] at hmul
    exact hmul.resolve_left hm₀.ne'
  filter_upwards [hS, hne] with p hp hn hfp
  exact hp ⟨hfp, hn⟩

private def cartSum (p : Plane) : Plane :=
  (cos p.1 + cos p.2, sin p.1 + sin p.2)

private def cartDer (p : Plane) : Plane →L[ℝ] Plane :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-sin p.1, -sin p.2; cos p.1, cos p.2]).toContinuousLinearMap

private theorem cartDer_spec (p : Plane) : HasStrictFDerivAt cartSum (cartDer p) p := by
  rw [cartDer, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  exact (hasStrictFDerivAt_fst.cos.add hasStrictFDerivAt_snd.cos).prodMk
    (hasStrictFDerivAt_fst.sin.add hasStrictFDerivAt_snd.sin)

private theorem cartDer_det (p : Plane) : (cartDer p).det = sin (p.2 - p.1) := by
  simp only [cartDer, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of, Real.sin_sub]
  ring

private theorem cartDer_regular : ∀ᵐ p, (cartDer p).det ≠ 0 := by
  simp only [cartDer_det]
  have hm : MeasurableSet {p : Plane | sin (p.2 - p.1) ≠ 0} :=
    (isOpen_ne_fun (continuous_sin.comp (continuous_snd.sub continuous_fst))
      continuous_const).measurableSet
  apply (Measure.ae_prod_iff_ae_ae hm).2
  refine ae_of_all _ fun x ↦ ?_
  have h : ∀ᵐ y ∂(volume : Measure ℝ), ∀ n : ℤ, y ≠ n * π + x :=
    ae_all_iff.mpr fun n ↦ Measure.ae_ne _ _
  filter_upwards [h] with y hy hsin
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  exact hy n (by linarith)

private def complexSum (p : Plane) : ℂ := step (p.1 : Θ) + step (p.2 : Θ)

private theorem complexSum_qmp : Measure.QuasiMeasurePreserving complexSum volume volume := by
  have h : complexSum = Complex.measurableEquivRealProd.symm ∘ cartSum := by
    funext p
    have hstep (u : ℝ) : step (u : Θ) = Complex.exp (u * Complex.I) := rfl
    apply Complex.ext <;> simp [complexSum, hstep, cartSum,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [h]
  exact Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.comp
    (quasi_of_det cartDer_spec cartDer_regular)

private theorem ac_law : doubleLaw law ≪ (volume : Measure ℂ) := by
  let σ : Measure ℝ := volume.restrict (Ioc 0 (0 + 2 * π))
  let arc : ℝ → ℂ := step ∘ ((↑) : ℝ → Θ)
  have harc : MeasurePreserving arc σ ((volume : Measure Θ).map step) :=
    (continuous_step.measurable.measurePreserving _).comp (AddCircle.measurePreserving_mk (2 * π) 0)
  have hhaar : haar ≪ (volume : Measure Θ) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    apply Measure.absolutelyContinuous_smul
    positivity
  have h : law ≪ σ.map arc := by
    rw [harc.map_eq]
    exact hhaar.map continuous_step.measurable
  unfold doubleLaw
  refine ((h.prod h).map (measurable_fst.add measurable_snd)).trans ?_
  rw [Measure.map_prod_map σ σ harc.measurable harc.measurable,
    Measure.map_map (measurable_fst.add measurable_snd) (harc.measurable.prodMap harc.measurable)]
  have hσ : σ ≪ volume := Measure.absolutelyContinuous_restrict
  exact (complexSum_qmp.mono_left (hσ.prod hσ)).absolutelyContinuous

end CircleLaw

/-- Normalized arclength on the unit circle is a symmetric step law, and
its two-fold convolution is absolutely continuous with respect to area. -/
theorem exists_stepLaw : ∃ μ : Measure ℂ, StepLaw μ :=
  ⟨CircleLaw.law, CircleLaw.prob_law, CircleLaw.neg_law, CircleLaw.unit_law,
    CircleLaw.support_law, CircleLaw.ac_law⟩

end

end HNBridge

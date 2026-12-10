import Submission.HN.HN5.Composition
import Submission.HN.HN5.PolarNull

/-! The bounded angular pullback tests for two unit summands, and reinsertion. -/
noncomputable section
open MeasureTheory Measure Set Filter Topology Real
open scoped ENNReal
namespace HN5.Slices
open HN5.Reinsert

def angles : Measure ℝ := volume.restrict (Ioc (-π) π)
def radii (L : ℝ) : Measure ℝ := volume.restrict (Icc (-L) L)
instance : IsFiniteMeasure angles := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
instance (L : ℝ) : IsFiniteMeasure (radii L) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

def pairSample (p : ℂ × ℝ) (θ : ℝ × ℝ) := p.1 + (p.2:ℂ)*cis θ.1 + cis θ.2
def pt (p : ℂ × ℝ) (θ : ℝ) := p.1 + (p.2:ℂ)*cis θ
private def realSample (v : (ℂ × ℝ) × (ℝ × ℝ)) :=
  (v.1.1.re + v.1.2 * cos v.2.1 + cos v.2.2, v.1.1.im + v.1.2 * sin v.2.1 + sin v.2.2)
private def J (t : ℝ × ℝ) := (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-sin t.1, -sin t.2; cos t.1, cos t.2]).toContinuousLinearMap
private theorem differentiates (x : ℂ) (t : ℝ × ℝ) : HasFDerivAt (fun q ↦ realSample ((x,1),q)) (J t) t := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := t)
  have h' := hasFDerivAt_snd (𝕜 := ℝ) (p := t)
  unfold realSample J; simp only [one_mul]; rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  simpa only [Pi.add_apply] using! (((h.cos.const_add x.re).add h'.cos).prodMk ((h.sin.const_add x.im).add h'.sin))
private theorem detJ (t : ℝ × ℝ) : (J t).det = sin (t.2 - t.1) := by
  simp only [J, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of, sin_sub]; ring
private theorem aeJ : ∀ᵐ t : ℝ × ℝ, sin (t.2-t.1) ≠ 0 := by
  rw [Measure.volume_eq_prod]; apply (Measure.ae_prod_iff_ae_ae ?_).2
  · apply ae_of_all; intro u
    filter_upwards [(countable_range (fun k : ℤ ↦ k*π + u)).ae_notMem volume] with v hv
    intro he; obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp he
    exact hv ⟨k, by dsimp; linarith⟩
  · exact (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
private theorem hfder (x : ℂ) : ∀ᵐ t : ℝ × ℝ, ∃ D, HasStrictFDerivAt realSample D ((x,1),t) ∧
    (D.comp (ContinuousLinearMap.inr ℝ (ℂ×ℝ) (ℝ×ℝ))).det ≠ 0 := by
  have h : ContDiff ℝ 1 realSample := by
    have h1 : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
    have h2 : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
    unfold realSample; fun_prop
  filter_upwards [aeJ] with t ht
  have hj := (h.contDiffAt (x := ((x,1), t))).hasStrictFDerivAt one_ne_zero
  refine ⟨_,hj,?_⟩
  rw [(hj.hasFDerivAt.comp t (hasFDerivAt_prodMk_right (x,1) t)).unique (differentiates x t), detJ]
  exact ht
private theorem toRealSample (p : ℂ × ℝ) (t : ℝ × ℝ) : Complex.measurableEquivRealProd (pairSample p t) = realSample (p,t) := by
  simp only [pairSample, realSample, Complex.measurableEquivRealProd_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, cis,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Two independent unit directions have a planar absolutely continuous translated sum law. -/
theorem qmp_pairSample (x : ℂ) {μ : Measure (ℝ×ℝ)} (hμ : μ ≪ volume) :
    QuasiMeasurePreserving (pairSample (x,1)) μ volume := by
  have hm (p : ℂ×ℝ) : Measurable (fun t ↦ realSample (p,t)) := by dsimp [realSample]; fun_prop
  have hcoords : QuasiMeasurePreserving (fun t ↦ realSample ((x,1),t)) volume volume := by
    refine ⟨hm _,AbsolutelyContinuous.mk fun s hsm hs ↦ ?_⟩
    rw [Measure.map_apply (hm _) hsm]
    let Z := (fun t ↦ realSample ((x,1),t)) ⁻¹' s
    let T := Z ∩ {t | sin (t.2-t.1) ≠ 0}
    apply measure_mono_null_ae (t := T)
    · filter_upwards [aeJ] with t ht using fun hz ↦ ⟨hz,ht⟩
    apply measure_null_of_locally_null; intro t ht
    let f := realSample
    have h : ContDiff ℝ 1 f := by
      have h1 : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
      have h2 : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
      unfold f realSample; fun_prop
    have hj := (h.contDiffAt (x := ((x,1), t))).hasStrictFDerivAt one_ne_zero
    obtain ⟨U,hU,hUo,C,hC⟩ := Composition.exists_chart_map_le volume hm hj
      (by rw [(hj.hasFDerivAt.comp t (hasFDerivAt_prodMk_right (x,1) t)).unique (differentiates x t), detJ]; exact ht.2)
    refine ⟨U ∩ T, inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin, ?_⟩
    have h0 := hC.self_of_nhds s
    rw [Measure.map_apply (hm _) hsm, Measure.smul_apply, hs, smul_zero, Measure.restrict_apply' hUo.measurableSet,
      nonpos_iff_eq_zero] at h0
    exact measure_mono_null (show U ∩ T ⊆ Z ∩ U from fun q hq ↦ ⟨hq.2.1,hq.1⟩) h0
  have he : Complex.measurableEquivRealProd.symm ∘ (fun t ↦ realSample ((x,1), t)) = pairSample (x,1) := by
    funext t; rw [Function.comp_apply, ← toRealSample, MeasurableEquiv.symm_apply_apply]
  rw [← he]; exact (Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.comp hcoords).mono_left hμ

/-- Varying centers and radii in a two-angle sampling test. -/
theorem pair_stability (x : ℂ) {μ : Measure (ℝ×ℝ)} [IsFiniteMeasure μ] (hμ : μ ≤ volume)
    {w : ℂ → ℝ} (hw : Measurable w) (hr : ∀ z, w z ∈ Icc 0 1) :
    Tendsto (fun p : ℂ×ℝ ↦ ∫ t, |w (pairSample p t) - w (pairSample (x,1) t)| ∂μ) (𝓝 (x,1)) (𝓝 0) := by
  let b := Complex.measurableEquivRealProd.symm
  have h := Composition.tendsto_comp_slices volume hμ (f := realSample)
    (fun p ↦ by dsimp only [realSample]; fun_prop) (ae_mono hμ (hfder x)) (hw.comp b.measurable) (fun z ↦ hr (b z))
  simpa only [Function.comp_apply, ← toRealSample, b, MeasurableEquiv.symm_apply_apply] using h

/-- Varying angle of the upper decomposer in reinsertion. -/
theorem U_stability {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≤ volume)
    {w : ℝ → ℝ} (hw : Measurable w) (hr : ∀ z, w z ∈ Icc 0 1) :
    Tendsto (fun p : ℂ×ℝ ↦ ∫ t, |w (U p.1 p.2 t) - w (t+π/3)| ∂μ) (𝓝 (0,1)) (𝓝 0) := by
  let f : (ℂ×ℝ)×ℝ → ℝ := fun p ↦ U p.1.1 p.1.2 p.2
  have hf : ∀ t : ℝ, (fderiv ℝ f ((0,1),t)).comp (ContinuousLinearMap.inr ℝ (ℂ×ℝ) ℝ) = ContinuousLinearMap.id ℝ ℝ := by
    intro t; apply ContinuousLinearMap.ext; intro h; exact fderiv_U_base_angle _ _
  have h := Composition.tendsto_comp_slices volume hμ (f := f)
    (fun p ↦ measurable_U.comp (measurable_const.prodMk measurable_id))
    (ae_of_all _ (fun t ↦ ⟨_, small_base.hasStrictFDerivAt_U t, by rw [hf]; simp⟩)) hw hr
  simpa only [f,U_base] using h

end HN5.Slices

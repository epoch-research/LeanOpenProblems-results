import Submission.HNLocal.TraceSum

namespace HNLocal.Stencil
open Set MeasureTheory Filter Metric Complex HNLocal.Trace
open scoped ENNReal Topology symmDiff

/-- Mismatches for a possibly very irregular angular mask on one fixed window. -/
def shiftError (A : Set ℝ) (d : ℝ) : Set ℝ := Ioo 0 1 ∩ (((fun t => t+d) ⁻¹' A) ∆ A)

/-- Arbitrary measurable masks are stable under a small constant shift, locally
in measure. No boundary-null or topological regularity assumption on the mask. -/
theorem translation_mask_error {A : Set ℝ} (hA : MeasurableSet A) :
    Tendsto (fun d => volume (shiftError A d)) (𝓝 0) (𝓝 0) := by
  let B := A ∩ Ioo (-1) 2
  let f : ℝ → C(ℝ,ℝ) := fun d => ⟨fun t => t+d, by fun_prop⟩
  have hB : volume B ≠ ∞ := ne_top_of_le_ne_top (measure_Ioo_lt_top.ne) (measure_mono inter_subset_right)
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry f
    (by change Continuous (fun u : ℝ × ℝ => u.2 + u.1); fun_prop)
  have h := tendsto_measure_symmDiff_preimage_nhds_zero (μ := volume) (ν := volume)
    (hf.tendsto 0) (.of_forall fun d => measurePreserving_add_right volume d)
    (measurePreserving_add_right volume 0) (hA.inter measurableSet_Ioo).nullMeasurableSet hB
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _ => bot_le)
  filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one] with d hd
  apply measure_mono; rintro t ⟨ht,hm⟩
  have ht₁ : t ∈ Ioo (-1:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have ht₂ : t+d ∈ Ioo (-1:ℝ) 2 := ⟨by linarith [ht.1,hd.1],by linarith [ht.2,hd.2]⟩
  simpa only [f,B,mem_symmDiff,mem_preimage,ContinuousMap.coe_mk,add_zero,mem_inter_iff,ht₁,ht₂,and_true] using hm

/-- Joint estimate for finitely many different shifts and masks, allowing all
shifts to depend on the same small planar displacement. -/
theorem joint_mask_error {α : Type*} [Fintype α] {A : α → Set ℝ} {d : α → ℂ → ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (hd : ∀ i, Tendsto (d i) (𝓝 0) (𝓝 0)) :
    Tendsto (fun w => volume (⋃ i, shiftError (A i) (d i w))) (𝓝 0) (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ (fun i _ => (translation_mask_error (hA i)).comp (hd i))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa [Function.comp_def] using h)
    (fun _ => bot_le) (fun w => measure_iUnion_fintype_le volume (fun i => shiftError (A i) (d i w)))

/-- Select one common displacement and rotation, satisfying any conull sampling
conditions, any sufficiently-small-displacement condition, and all nominal masks. -/
theorem select_pose {α : Type*} [Fintype α] {A : α → Set ℝ} {d : α → ℂ → ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (hd : ∀ i, Tendsto (d i) (𝓝 0) (𝓝 0))
    {OK : ℂ → ℝ → Prop} (hOK : ∀ᵐ w : ℂ, ∀ᵐ t : ℝ, OK w t)
    {P : ℂ → Prop} (hP : ∀ᶠ w in 𝓝 0, P w) :
    ∃ w : ℂ, ∃ t : ℝ, P w ∧ OK w t ∧ ∀ i, (t+d i w ∈ A i ↔ t ∈ A i) := by
  let I := Ioo (0:ℝ) 1
  let E (w : ℂ) := ⋃ i, shiftError (A i) (d i w)
  have hI : 0 < volume I := by simp [I]
  have hU := hP.and ((joint_mask_error hA hd).eventually (gt_mem_nhds hI))
  obtain ⟨w,⟨hw,hsmall⟩,hwOK⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((volume : Measure ℂ).measure_pos_of_mem_nhds hU).ne' (ae_restrict_of_ae hOK)
  have hgood : volume (I \ E w) ≠ 0 := by
    intro hz
    have H := measure_le_inter_add_sdiff I (E w) (μ := volume)
    rw [hz,add_zero] at H
    exact hsmall.not_ge (H.trans (measure_mono inter_subset_right))
  obtain ⟨t,ht,hOK'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hgood (ae_restrict_of_ae hwOK)
  refine ⟨w,t,hw,hOK',fun i => ?_⟩
  have hnot : t ∉ shiftError (A i) (d i w) := fun ht' => ht.2 (mem_iUnion.2 ⟨i,ht'⟩)
  have htI := ht.1
  simp only [shiftError,mem_inter_iff,show t ∈ Ioo 0 1 from htI,true_and,mem_symmDiff,mem_preimage] at hnot
  tauto

/-- The rotated, pretranslated copy of a fixed site has an absolutely continuous
planar marginal. This is a Fubini statement in the two genuinely sampled parameters. -/
theorem ae_moved_site {P : ℂ → Prop} (h : ∀ᵐ x : ℂ, P x) (p z : ℂ) :
    ∀ᵐ w : ℂ, ∀ᵐ t : ℝ, P (p+phase t*(z+w)) := by
  have H : Measure.QuasiMeasurePreserving (fun q : ℂ × ℝ => p + phase q.2*(z+q.1)) volume volume := by
    apply QuasiMeasurePreserving.prod_of_left (by fun_prop)
    apply Filter.Eventually.of_forall; intro t
    exact ((measurePreserving_add_left volume p).comp
      ((rotation (Circle.exp t)).measurePreserving.comp (measurePreserving_add_left volume z))).quasiMeasurePreserving
  exact Measure.ae_ae_of_ae_prod (H.ae h)

end HNLocal.Stencil

import Mathlib

noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology ENNReal Real Matrix

namespace CircleAC

section Jacobian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Removing the critical set, a smooth equidimensional map is locally nonsingular in measure. -/
theorem quasiMeasurePreserving_of_ae_det_ne_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} (hf : ContDiff ℝ 1 f)
    (hr : ∀ᵐ x ∂μ, (fderiv ℝ f x).det ≠ 0) : QuasiMeasurePreserving f μ μ := by
  classical
  refine ⟨hf.continuous.measurable, .mk fun s hs hs0 => ?_⟩
  rw [map_apply hf.continuous.measurable hs]
  let R : Set E := {x | (fderiv ℝ f x).det ≠ 0}
  let S := (f ⁻¹' s) ∩ R
  have hR : IsOpen R := isOpen_ne_fun
    (ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv one_ne_zero)) continuous_const
  have hS : MeasurableSet S := (hs.preimage hf.continuous.measurable).inter hR.measurableSet
  have heq : f ⁻¹' s =ᵐ[μ] S := by
    filter_upwards [hr] with x hx
    apply propext
    change x ∈ f ⁻¹' s ↔ x ∈ f ⁻¹' s ∧ (fderiv ℝ f x).det ≠ 0
    simp [hx]
  rw [measure_congr heq]
  apply measure_null_of_locally_null S
  intro x hx
  let e := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hx.2
  have he : HasStrictFDerivAt f (e : E →L[ℝ] E) x := by
    simpa [e] using hf.contDiffAt (x:=x) |>.hasStrictFDerivAt one_ne_zero
  let φ := he.toOpenPartialHomeomorph f
  let U := S ∩ φ.source
  have hU : MeasurableSet U := hS.inter φ.open_source.measurableSet
  refine ⟨U, Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (φ.open_source.mem_nhds he.mem_toOpenPartialHomeomorph_source)), ?_⟩
  have hj := lintegral_abs_det_fderiv_le_addHaar_image μ hU
    (fun z _ => ((hf.differentiable one_ne_zero z).hasFDerivAt).hasFDerivWithinAt)
    (φ.injOn.mono (inter_subset_right (s := S)))
  have him : μ (f '' U) = 0 := measure_mono_null (by
    rintro _ ⟨y, hy, rfl⟩; exact hy.1.1) hs0
  have hint : (∫⁻ y in U, ENNReal.ofReal |(fderiv ℝ f y).det| ∂μ) = 0 :=
    nonpos_iff_eq_zero.mp (hj.trans_eq him)
  have hm : Measurable (fun y : E => ENNReal.ofReal |(fderiv ℝ f y).det|) :=
    ENNReal.continuous_ofReal.measurable.comp
      (ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv one_ne_zero)).abs.measurable
  have hd := (ae_restrict_iff' hU).1 ((lintegral_eq_zero_iff hm).mp hint)
  have hpU : ∀ᵐ y ∂μ, y ∉ U := by
    filter_upwards [hd] with y hy hyU
    have hp := ENNReal.ofReal_pos.mpr (abs_pos.mpr hyU.1.2)
    exact hp.ne' (hy hyU)
  simpa [ae_iff] using hpU
end Jacobian

/-- Coordinates of the sum of two oriented radii (negative radii permitted). -/
def circlePair (r s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (r * Real.cos p.1 + s * Real.cos p.2, r * Real.sin p.1 + s * Real.sin p.2)

lemma hasFDerivAt_circlePair (r s : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (circlePair r s) (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
      !![r*(-Real.sin p.1), s*(-Real.sin p.2); r*Real.cos p.1, s*Real.cos p.2]).toContinuousLinearMap p := by
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! HasFDerivAt.prodMk (𝕜 := ℝ)
    (((Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hasFDerivAt_fst).const_smul r |>.add
      (((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hasFDerivAt_snd).const_smul s))
    (((Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hasFDerivAt_fst).const_smul r |>.add
      (((Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hasFDerivAt_snd).const_smul s)) using 2 <;>
    simp [smul_smul, neg_smul _ (ContinuousLinearMap.fst ℝ ℝ ℝ),
      neg_smul _ (ContinuousLinearMap.snd ℝ ℝ ℝ)]

lemma det_circlePair (r s : ℝ) (p : ℝ × ℝ) :
    (fderiv ℝ (circlePair r s) p).det = r * s * Real.sin (p.2 - p.1) := by
  rw [(hasFDerivAt_circlePair r s p).fderiv, LinearMap.det_toContinuousLinearMap,
    LinearMap.det_toLin, Matrix.det_fin_two_of, Real.sin_sub]
  ring

lemma ae_sin_sub_ne_zero : ∀ᵐ p : ℝ × ℝ, Real.sin (p.2 - p.1) ≠ 0 := by
  rw [volume_eq_prod]
  refine (ae_prod_iff_ae_ae (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet).2
    (ae_of_all _ fun x => ?_)
  have hz : {y : ℝ | Real.sin (y-x) = 0}.Countable := by
    apply (Set.countable_range (fun n : ℤ => x + n * Real.pi)).mono
    intro y hy
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hy
    exact ⟨n, by linarith⟩
  exact ae_iff.mpr (by simpa using hz.measure_zero volume)

lemma quasiMeasurePreserving_circlePair {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    QuasiMeasurePreserving (circlePair r s) volume volume := by
  apply quasiMeasurePreserving_of_ae_det_ne_zero _ (by fun_prop [circlePair])
  filter_upwards [ae_sin_sub_ne_zero] with p hp
  simpa only [det_circlePair] using mul_ne_zero (mul_ne_zero hr hs) hp

lemma quasiMeasurePreserving_angleSum {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    QuasiMeasurePreserving (fun p : ℝ × ℝ => circleMap 0 r p.1 + circleMap 0 s p.2)
      volume volume := by
  convert! Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.comp
    (quasiMeasurePreserving_circlePair hr hs) using 1
  funext p; apply Complex.ext <;> simp [circleMap, circlePair, Complex.exp_mul_I, ←Complex.ofReal_cos, ←Complex.ofReal_sin]

/-- Probability measure on one turn of the angle parameter. -/
def angleMeasure : Measure ℝ := (ENNReal.ofReal (2 * Real.pi))⁻¹ •
  volume.restrict (Ioc 0 (2 * Real.pi))

instance angleMeasure_prob : IsProbabilityMeasure angleMeasure := by
  rw [isProbabilityMeasure_iff, angleMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr Real.two_pi_pos) ENNReal.ofReal_ne_top

/-- Uniform measure on the plane circle of radius `|r|` about zero. -/
def circleLaw (r : ℝ) : Measure ℂ := angleMeasure.map (circleMap 0 r)

instance circleLaw_prob (r : ℝ) : IsProbabilityMeasure (circleLaw r) :=
  Measure.isProbabilityMeasure_map (continuous_circleMap 0 r).measurable.aemeasurable

lemma angleMeasure_ac : angleMeasure ≪ volume :=
  (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _

/-- The two-angle Jacobian argument, also for arbitrary absolutely continuous angular laws. -/
lemma circlePair_sum_ac {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0)
    {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] (hμ : μ ≪ volume) (hν : ν ≪ volume) :
    (((μ.map (circleMap 0 r)).prod (ν.map (circleMap 0 s))).map (fun p : ℂ × ℂ => p.1+p.2)) ≪
      (volume : Measure ℂ) := by
  rw [map_prod_map μ ν (continuous_circleMap ..).measurable (continuous_circleMap ..).measurable,
    map_map (by fun_prop) (by fun_prop)]
  exact ((quasiMeasurePreserving_angleSum hr hs).mono_left (hμ.prod hν)).absolutelyContinuous

lemma circlePair_sub_ac {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0)
    {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] (hμ : μ ≪ volume) (hν : ν ≪ volume) :
    (((μ.map (circleMap 0 r)).prod (ν.map (circleMap 0 s))).map (fun p : ℂ × ℂ => p.2-p.1)) ≪
      (volume : Measure ℂ) := by
  rw [map_prod_map μ ν (continuous_circleMap ..).measurable (continuous_circleMap ..).measurable,
    map_map (by fun_prop) (by fun_prop)]
  convert! ((quasiMeasurePreserving_angleSum (neg_ne_zero.mpr hr) hs).mono_left
    (hμ.prod hν)).absolutelyContinuous using 4
  simp [circleMap, sub_eq_add_neg, add_comm]

/-- Uniform angular probability on the unit circle. -/
abbrev σ := circleLaw 1

theorem sigma_sum_ac : ((σ.prod σ).map (fun p : ℂ × ℂ => p.1 + p.2)) ≪ volume :=
  circlePair_sum_ac one_ne_zero one_ne_zero angleMeasure_ac angleMeasure_ac

theorem sigma_sub_ac : ((σ.prod σ).map (fun p : ℂ × ℂ => p.2 - p.1)) ≪ volume :=
  circlePair_sub_ac one_ne_zero one_ne_zero angleMeasure_ac angleMeasure_ac

lemma ae_norm_circleLaw (r : ℝ) : ∀ᵐ x ∂circleLaw r, ‖x‖ = |r| := by
  apply (ae_map_iff (continuous_circleMap ..).measurable.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  exact ae_of_all _ (norm_circleMap_zero r)

lemma open_pos_circleLaw {U : Set ℂ} (hU : IsOpen U) {r : ℝ}
    (hne : (U ∩ Metric.sphere 0 |r|).Nonempty) : 0 < circleLaw r U := by
  obtain ⟨x, hxU, hxs⟩ := hne
  rw [← image_circleMap_Ioc 0 r] at hxs
  obtain ⟨t, ht, rfl⟩ := hxs
  let V := circleMap 0 r ⁻¹' U
  have hv : IsOpen V := hU.preimage (continuous_circleMap ..)
  have hn : t ∈ closure (Ioo 0 (2*Real.pi)) := by
    rw [closure_Ioo Real.two_pi_pos.ne]
    exact ⟨ht.1.le, ht.2⟩
  have h := mem_closure_iff.mp hn _ hv hxU
  have hp := (hv.inter isOpen_Ioo).measure_pos volume h
  rw [circleLaw, map_apply (continuous_circleMap ..).measurable hU.measurableSet,
    angleMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hU.measurableSet.preimage (continuous_circleMap ..).measurable)]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (ne_of_gt (hp.trans_le
    (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))))

theorem integral_circleLaw {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℝ) {f : ℂ → F} (hf : AEStronglyMeasurable f (circleLaw r)) :
    (∫ x, f x ∂circleLaw r) = Real.circleAverage f 0 r := by
  rw [circleLaw, integral_map (continuous_circleMap ..).measurable.aemeasurable hf,
    angleMeasure, integral_smul_measure, Real.circleAverage,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le]

end CircleAC

namespace CircleAC

lemma circleLaw_neg (r : ℝ) : circleLaw (-r) = circleLaw r := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_circleLaw _ f.continuous.aestronglyMeasurable,
    integral_circleLaw _ f.continuous.aestronglyMeasurable, Real.circleAverage_neg_radius]

lemma measurePreserving_neg_circleLaw (r : ℝ) :
    MeasurePreserving (fun x : ℂ => -x) (circleLaw r) (circleLaw r) := by
  refine ⟨measurable_neg, ?_⟩
  conv_rhs => rw [← circleLaw_neg r]
  rw [circleLaw, map_map measurable_neg (continuous_circleMap ..).measurable, circleLaw]
  congr 1
  funext t
  simp [circleMap]

end CircleAC


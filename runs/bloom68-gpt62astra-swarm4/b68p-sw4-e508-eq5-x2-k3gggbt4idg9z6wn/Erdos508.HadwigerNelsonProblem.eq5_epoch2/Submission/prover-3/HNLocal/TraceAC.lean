import Submission.HNLocal.Basic

namespace HNLocal
open Set MeasureTheory Filter Metric Complex
open scoped ENNReal Topology

namespace Trace

@[fun_prop] theorem continuous_phase : Continuous phase := by unfold phase; fun_prop
@[fun_prop] theorem measurable_phase : Measurable phase := continuous_phase.measurable
@[fun_prop] theorem contDiff_phase : ContDiff ℝ ⊤ phase := by
  unfold phase
  have h : ContDiff ℝ ⊤ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop
@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by simp [phase]
theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

theorem phase_periodic : Function.Periodic phase (2 * Real.pi) := by
  intro t; rw [phase_add]; simp [phase, Complex.exp_mul_I]

private noncomputable def pairMap (u : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos u.1 + Real.cos u.2, Real.sin u.1 + Real.sin u.2)

private noncomputable def pairD (u : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-Real.sin u.1, -Real.sin u.2; Real.cos u.1, Real.cos u.2]).toContinuousLinearMap

private theorem hasD (u : ℝ × ℝ) : HasFDerivAt pairMap (pairD u) u := by
  unfold pairD
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! HasFDerivAt.prodMk (𝕜 := ℝ)
    (((Real.hasDerivAt_cos u.1).comp_hasFDerivAt u hasFDerivAt_fst).add
      ((Real.hasDerivAt_cos u.2).comp_hasFDerivAt u hasFDerivAt_snd))
    (((Real.hasDerivAt_sin u.1).comp_hasFDerivAt u hasFDerivAt_fst).add
      ((Real.hasDerivAt_sin u.2).comp_hasFDerivAt u hasFDerivAt_snd)) using 2

private theorem det_pairD (u : ℝ × ℝ) : (pairD u).det = Real.sin (u.2 - u.1) := by
  simp [pairD, LinearMap.det_toLin, Matrix.det_fin_two_of, Real.sin_sub]; ring

private theorem det_ae : ∀ᵐ u : ℝ × ℝ, (pairD u).det ≠ 0 := by
  simp_rw [det_pairD]
  apply (Measure.ae_prod_iff_ae_ae (by exact (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet)).2
  apply ae_of_all; intro t
  have h : (Set.range fun k : ℤ => (k : ℝ) * Real.pi + t).Countable := countable_range _
  filter_upwards [h.ae_notMem (μ := volume)] with s hs hz
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hz
  exact hs ⟨k, by linarith⟩

private theorem pairMap_qmp : Measure.QuasiMeasurePreserving pairMap volume volume := by
  have hdiff : ContDiff ℝ 1 pairMap := by unfold pairMap; fun_prop
  have hm := hdiff.continuous.measurable
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun N hN hnull => ?_⟩
  rw [Measure.map_apply hm hN, ← Measure.restrict_eq_zero, ← ae_eq_bot, ← empty_mem_iff_bot]
  let μ := (volume : Measure (ℝ × ℝ)).restrict (pairMap ⁻¹' N)
  filter_upwards [show ∀ᵐ x ∂μ, x ∈ μ.support from μ.support_mem_ae,
    show ∀ᵐ x ∂μ, (pairD x).det ≠ 0 from ae_restrict_of_ae det_ae] with x hx hd
  have hunit := (LinearMap.isUnit_iff_isUnit_det (pairD x).toLinearMap).2 (isUnit_iff_ne_zero.2 hd)
  have hb := (Module.End.isUnit_iff _).1 hunit
  let e := ContinuousLinearEquiv.ofBijective (pairD x)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have he : HasFDerivAt pairMap (e : _ →L[ℝ] _) x := hasD x
  let g := hdiff.contDiffAt.toOpenPartialHomeomorph pairMap he one_ne_zero
  have hgs : x ∈ g.source := hdiff.contDiffAt.mem_toOpenPartialHomeomorph_source he one_ne_zero
  have hpos := (Measure.mem_support_iff_forall x).mp hx _ (g.open_source.mem_nhds hgs)
  let B := g.source ∩ pairMap ⁻¹' N
  have hB : MeasurableSet B := g.open_source.measurableSet.inter (hm hN)
  have hineq := lintegral_abs_det_fderiv_le_addHaar_image volume hB
    (fun y _ => (hasD y).hasFDerivWithinAt) (g.injOn.mono (show B ⊆ g.source from inter_subset_left))
  have hnull' : volume (pairMap '' B) = 0 := measure_mono_null (image_subset_iff.mpr inter_subset_right) hnull
  rw [hnull'] at hineq
  have hh := (setLIntegral_eq_zero_iff hB (show Measurable (fun y => ENNReal.ofReal |(pairD y).det|) by
    simp_rw [det_pairD]; fun_prop)).1 (nonpos_iff_eq_zero.mp hineq)
  have hempty : ∀ᵐ y : ℝ × ℝ, y ∉ B := by
    filter_upwards [hh, det_ae] with y h hy hB'
    exact (ENNReal.ofReal_pos.2 (abs_pos.2 hy)).ne' (h hB')
  rw [show μ g.source = volume B from Measure.restrict_apply g.open_source.measurableSet] at hpos
  apply hpos.ne'
  simpa using ae_iff.mp hempty

/-- The two-angle sum law is absolutely continuous, without excluding any prescribed center. -/
theorem phaseSum_qmp (p : ℂ) : Measure.QuasiMeasurePreserving
    (fun u : ℝ × ℝ => p + phase u.1 + phase u.2) volume volume := by
  have hh := (measurePreserving_add_left (volume : Measure ℂ) p).quasiMeasurePreserving.comp
    ((Complex.volume_preserving_equiv_real_prod.symm _).quasiMeasurePreserving.comp pairMap_qmp)
  convert! hh using 1
  funext u
  apply Complex.ext <;> simp [Function.comp_def, pairMap, phase, add_assoc, Complex.measurableEquivRealProd, Complex.equivRealProdCLM_symm_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

end Trace
end HNLocal

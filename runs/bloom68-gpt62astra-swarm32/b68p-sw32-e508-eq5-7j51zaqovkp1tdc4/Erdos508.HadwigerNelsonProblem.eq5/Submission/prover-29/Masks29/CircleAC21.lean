import FormalConjecturesUtil

/-! Absolute continuity of planar sums of unit directions. -/
open Set MeasureTheory MeasureTheory.Measure Filter Metric Topology
open scoped ENNReal NNReal Topology Matrix
noncomputable section
namespace CircleAC21

/-- A differentiable map with nonsingular derivative over `s` cannot collapse a
positive-measure subset of `s` to a null set. No injectivity is needed. -/
lemma null_of_image_null_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hd : ∀ x ∈ s, (f' x).det ≠ 0)
    (hs : μ (f '' s) = 0) : μ s = 0 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hS
  · simp
  have key (A : E →L[ℝ] E) : ∃ δ : ℝ≥0, 0 < δ ∧
      (A.det ≠ 0 → ∀ t : Set E, ApproximatesLinearOn f A t δ → μ (f '' t) = 0 → μ t = 0) := by
    by_cases hA : A.det = 0
    · exact ⟨1, one_pos, fun h => (h hA).elim⟩
    let m : ℝ≥0 := Real.toNNReal (|A.det| / 2)
    have hp : 0 < |A.det| := abs_pos.mpr hA
    have hm : 0 < m := (Real.toNNReal_pos).mpr (by positivity)
    have hm' : (m : ℝ≥0∞) < ENNReal.ofReal |A.det| := by
      change ENNReal.ofReal (|A.det| / 2) < ENNReal.ofReal |A.det|
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.2 (half_lt_self hp)
    obtain ⟨δ,hδ,hδp⟩ := ((mul_le_addHaar_image_of_lt_det μ A hm').and self_mem_nhdsWithin).exists
    refine ⟨δ,hδp,fun _ t ht h0 => ?_⟩
    have h := hδ t f ht
    simpa [h0,hm.ne'] using h
  choose δ hδp hδ using key
  obtain ⟨t,A,_,ht,hf',hA⟩ := exists_closed_cover_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf δ
    (fun A => (hδp A).ne')
  have h0 (n : ℕ) : μ (s ∩ t n) = 0 := by
    obtain ⟨x,hxs,hAx⟩ := hA hS n
    exact hδ (A n) (hAx ▸ hd x hxs) _ (hf' n) (measure_mono_null (image_mono inter_subset_left) hs)
  rw [← measure_iUnion_null_iff] at h0
  exact measure_mono_null (by rw [← inter_iUnion]; exact subset_inter Subset.rfl ht) h0

private def F (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos p.1 + Real.cos p.2, Real.sin p.1 + Real.sin p.2)
private def dF (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
 (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
   !![-Real.sin p.1, -Real.sin p.2; Real.cos p.1, Real.cos p.2]).toContinuousLinearMap
private lemma F_has (p : ℝ × ℝ) : HasFDerivAt F (dF p) p := by
  unfold dF
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert (HasFDerivAt.prodMk (𝕜 := ℝ)
    (((Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hasFDerivAt_fst).add
      ((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hasFDerivAt_snd))
    (((Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hasFDerivAt_fst).add
      ((Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hasFDerivAt_snd))) using 1 <;> rfl
private lemma dF_det (p : ℝ × ℝ) : (dF p).det = Real.sin (p.2 - p.1) := by
  simp only [dF, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of,
    Real.sin_sub]
  ring
private lemma dF_regular : ∀ᵐ p : ℝ × ℝ, (dF p).det ≠ 0 := by
  simp_rw [dF_det]
  rw [Measure.volume_eq_prod, ae_prod_iff_ae_ae]
  · refine ae_of_all _ fun x => ?_
    have h (n : ℤ) : ∀ᵐ y : ℝ, y ≠ n * Real.pi + x := volume.ae_ne _
    filter_upwards [ae_all_iff.mpr h] with y hy
    rintro h0
    obtain ⟨n,hny⟩ := Real.sin_eq_zero_iff.mp h0
    exact hy n (by linarith)
  · exact (isClosed_eq (by fun_prop) continuous_const).measurableSet.compl

private lemma F_qmp : QuasiMeasurePreserving F volume volume := by
  have hm : Measurable F := (continuous_iff_continuousAt.mpr fun p => (F_has p).continuousAt).measurable
  refine ⟨hm, AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [map_apply hm hs]
  let t := F ⁻¹' s ∩ {p | (dF p).det ≠ 0}
  have h : F ⁻¹' s =ᵐ[volume] t := by
    filter_upwards [dF_regular] with p hp
    change (p ∈ F ⁻¹' s) = (p ∈ F ⁻¹' s ∧ (dF p).det ≠ 0)
    simp [hp]
  rw [measure_congr h]
  exact null_of_image_null_regular volume (s := t) (f' := dF)
    (fun x _ => (F_has x).hasFDerivWithinAt) (fun x hx => hx.2)
    (measure_mono_null (by rintro _ ⟨y,hy,rfl⟩; exact hy.1) h0)

/-- Parametrizing the sum of two angular variables by the whole real-angle plane
is quasi-measure-preserving with respect to area. -/
theorem qmp_sum_unit : QuasiMeasurePreserving
    (fun p : ℝ × ℝ => (Circle.exp p.1 : ℂ) + (Circle.exp p.2 : ℂ)) volume volume := by
  have h := Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.comp F_qmp
  convert h using 1 <;> first | rfl | (funext p; apply Complex.ext <;> simp [F, Function.comp_def, Circle.coe_exp])

/-- Pushforward arc measures with absolutely continuous angle laws have
absolutely continuous planar convolution. Covers normalized restricted Lebesgue
on `[0,2π)` and also arbitrary bounded angular weights. -/
theorem conv_arc_ac (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (hμ : μ ≪ volume) (hν : ν ≪ volume) :
    (μ.map (fun t => (Circle.exp t : ℂ))).conv (ν.map (fun t => (Circle.exp t : ℂ))) ≪ volume := by
  let f := fun t : ℝ => (Circle.exp t : ℂ)
  have hf : Measurable f := (continuous_subtype_val.comp Circle.exp.continuous).measurable
  change Measure.map (fun p : ℂ × ℂ => p.1 + p.2) ((μ.map f).prod (ν.map f)) ≪ volume
  rw [map_prod_map _ _ hf hf, map_map (by fun_prop) (hf.prodMap hf)]
  exact ((hμ.prod hν).map qmp_sum_unit.measurable).trans qmp_sum_unit.absolutelyContinuous

#print axioms qmp_sum_unit
#print axioms conv_arc_ac
end CircleAC21

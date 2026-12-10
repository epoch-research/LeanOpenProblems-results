import FormalConjecturesUtil

/-!
# A symmetric step distribution on the unit circle

Use the graph of the upper semicircle over a uniformly distributed horizontal
coordinate, together with its antipodal copy.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HNReg

private noncomputable def arc (x : ℝ) : ℂ := ⟨x, Real.sqrt (1 - x ^ 2)⟩

private lemma continuous_arc : Continuous arc := by
  change Continuous (Complex.equivRealProdCLM.symm ∘ fun x : ℝ ↦ (x, Real.sqrt (1 - x ^ 2)))
  exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)

private lemma measurable_antipodalArc : Measurable (fun x ↦ -arc x) := continuous_arc.neg.measurable

private noncomputable def strip : Measure ℝ := volume.restrict (Ioo (-1) 1)

/-- A uniform horizontal coordinate on each of two antipodal semicircles,
with equal weight for the two semicircles. -/
noncomputable def steps : Measure ℂ :=
  (4 : ℝ≥0∞)⁻¹ • (strip.map arc + strip.map (fun x ↦ -arc x))

instance : IsProbabilityMeasure steps where
  measure_univ := by
    simp only [steps, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
      Measure.map_apply continuous_arc.measurable MeasurableSet.univ,
      Measure.map_apply measurable_antipodalArc MeasurableSet.univ,
      preimage_univ, strip, Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem steps_symm : Measure.map (fun z : ℂ ↦ -z) steps = steps := by
  rw [steps, Measure.map_smul, Measure.map_add _ _ measurable_neg,
    Measure.map_map measurable_neg continuous_arc.measurable,
    Measure.map_map measurable_neg measurable_antipodalArc]
  simp [Function.comp_def, add_comm]

private lemma arc_unit (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : ‖arc x‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  change Real.sqrt (x ^ 2 + Real.sqrt (1 - x ^ 2) ^ 2) = 1
  have hx' : 0 ≤ 1 - x ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2.le)]
  rw [Real.sq_sqrt hx', add_sub_cancel, Real.sqrt_one]

theorem steps_unit : ∀ᵐ z ∂steps, ‖z‖ = 1 := by
  have h : ∀ᵐ x ∂strip, ‖arc x‖ = 1 :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo).mono arc_unit
  unfold steps
  apply Measure.ae_smul_measure
  rw [ae_add_measure_iff, ae_map_iff continuous_arc.measurable.aemeasurable (by measurability),
    ae_map_iff measurable_antipodalArc.aemeasurable (by measurability)]
  simpa using And.intro h h

private lemma strip_map_pos (f : ℝ → ℂ) (hf : Continuous f) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) {V : Set ℂ} (hV : IsOpen V) (hxV : f x ∈ V) :
    0 < strip.map f V := by
  rw [Measure.map_apply hf.measurable hV.measurableSet, strip,
    Measure.restrict_apply (hf.measurable hV.measurableSet)]
  have hc : x ∈ closure (Ioo (-1 : ℝ) 1) := by rwa [closure_Ioo (by norm_num)]
  exact ((hV.preimage hf).inter isOpen_Ioo).measure_pos volume
    (mem_closure_iff.mp hc _ (hV.preimage hf) hxV)

private lemma arc_re_eq {u : ℂ} (hu : ‖u‖ = 1) (hi : 0 ≤ u.im) : arc u.re = u := by
  apply Complex.ext
  · rfl
  · change Real.sqrt (1 - u.re ^ 2) = u.im
    have h := Complex.sq_norm_sub_sq_re u
    rw [hu, one_pow] at h
    rw [h, Real.sqrt_sq hi]

private lemma re_mem {u : ℂ} (hu : ‖u‖ = 1) : u.re ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp (hu ▸ Complex.abs_re_le_norm u)

theorem steps_pos : ∀ {u : ℂ}, ‖u‖ = 1 → ∀ {V : Set ℂ}, IsOpen V → u ∈ V → 0 < steps V := by
  intro u hu V hV huV
  rw [steps, Measure.smul_apply, smul_eq_mul, Measure.add_apply]
  refine ENNReal.mul_pos_iff.mpr ⟨by norm_num, ?_⟩
  by_cases hi : 0 ≤ u.im
  · apply lt_of_lt_of_le _ le_self_add
    apply strip_map_pos arc continuous_arc (re_mem hu) hV
    rwa [arc_re_eq hu hi]
  · apply lt_of_lt_of_le _ le_add_self
    have hnu : ‖-u‖ = 1 := by simpa using hu
    apply strip_map_pos (fun x ↦ -arc x) continuous_arc.neg (re_mem hnu) hV
    rw [arc_re_eq hnu (by simpa using (le_of_not_ge hi)), neg_neg]
    exact huV

/- The pair of horizontal coordinates has absolutely continuous law. -/

private lemma re_qmp : Measure.QuasiMeasurePreserving Complex.re steps volume := by
  refine ⟨Complex.continuous_re.measurable, ?_⟩
  rw [steps, Measure.map_smul, Measure.map_add _ _ Complex.continuous_re.measurable,
    Measure.map_map Complex.continuous_re.measurable continuous_arc.measurable,
    Measure.map_map Complex.continuous_re.measurable measurable_antipodalArc]
  apply Measure.AbsolutelyContinuous.smul_left
  apply Measure.AbsolutelyContinuous.add_left
  · change strip.map id ≪ volume
    rw [Measure.map_id]
    exact Measure.absolutelyContinuous_restrict
  · change strip.map (Neg.neg : ℝ → ℝ) ≪ volume
    have h : strip ≪ volume := Measure.absolutelyContinuous_restrict
    exact (h.map measurable_neg).trans (Measure.map_neg_eq_self volume).absolutelyContinuous

private lemma pairRe_qmp : Measure.QuasiMeasurePreserving (Prod.map Complex.re Complex.re)
    (steps.prod steps) volume :=
  QuasiMeasurePreserving.prodMap re_qmp re_qmp

private lemma ae_distinct_re : ∀ᵐ p : ℝ × ℝ, p.2 ≠ p.1 ∧ p.2 ≠ -p.1 := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  exact .of_forall fun x ↦ (volume.ae_ne x).and (volume.ae_ne (-x))

/- In real coordinates, the sum admits two smooth inverse branches for the pair
of horizontal coordinates off the degenerate radii. -/

private def radSq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

private def regular : Set (ℝ × ℝ) := {p | 0 < radSq p ∧ radSq p < 4}

private noncomputable def halfTerm (p : ℝ × ℝ) : ℝ :=
  p.2 * Real.sqrt ((4 - radSq p) / radSq p)

private noncomputable def branch (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + ε * halfTerm p) / 2, (p.1 - ε * halfTerm p) / 2)

private lemma branch_diff (ε : ℝ) : DifferentiableOn ℝ (branch ε) regular := by
  intro p hp
  have hR : DifferentiableAt ℝ radSq p := by unfold radSq; fun_prop
  have h0 : radSq p ≠ 0 := hp.1.ne'
  have h1 : (4 - radSq p) / radSq p ≠ 0 := (div_pos (sub_pos.mpr hp.2) hp.1).ne'
  apply DifferentiableAt.differentiableWithinAt
  unfold branch halfTerm
  fun_prop (disch := assumption)

private lemma recover {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hxy : v.re ≠ u.re) (hxy' : v.re ≠ -u.re) :
    let p := Complex.measurableEquivRealProd (u + v)
    p ∈ regular ∧ (branch 1 p = (u.re, v.re) ∨ branch (-1) p = (u.re, v.re)) := by
  let p := Complex.measurableEquivRealProd (u + v)
  have ha : p.1 = u.re + v.re := rfl
  have hb : p.2 = u.im + v.im := rfl
  let e := u.re - v.re
  let f := u.im - v.im
  have hU := Complex.sq_norm_sub_sq_re u
  have hV := Complex.sq_norm_sub_sq_re v
  rw [hu, one_pow] at hU
  rw [hv, one_pow] at hV
  have hperp : p.1 * e = -(p.2 * f) := by
    dsimp [e, f]; rw [ha, hb]; linarith only [hU, hV]
  have hsum : radSq p + e^2 + f^2 = 4 := by
    dsimp only [radSq, e, f]; rw [ha, hb]; linarith only [hU, hV]
  have hR : 0 < radSq p := by
    have ha0 : p.1 ≠ 0 := by rw [ha]; intro h; apply hxy'; linarith
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha0) (sq_nonneg _)
  have h4 : radSq p < 4 := by
    have he0 : e ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    linarith only [hsum, sq_pos_of_ne_zero he0, sq_nonneg f]
  refine ⟨⟨hR, h4⟩, ?_⟩
  have hsq : e ^ 2 * radSq p = p.2 ^ 2 * (4 - radSq p) := calc
    e ^ 2 * radSq p = (p.1 * e)^2 + p.2^2 * e^2 := by unfold radSq; ring
    _ = p.2^2 * (e^2 + f^2) := by rw [hperp]; ring
    _ = p.2^2 * (4 - radSq p) := by rw [show e^2 + f^2 = 4 - radSq p by linarith only [hsum]]
  have heq : e ^ 2 = halfTerm p ^ 2 := by
    rw [halfTerm, mul_pow, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr h4.le) hR.le),
      ← mul_div_assoc, eq_div_iff hR.ne']
    exact hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
  · left
    apply Prod.ext <;> dsimp only [branch, Prod.fst, Prod.snd] <;> rw [one_mul, ha] <;>
      dsimp only [e] at h <;> linarith only [h]
  · right
    apply Prod.ext <;> dsimp only [branch, Prod.fst, Prod.snd] <;> rw [neg_one_mul, ha] <;>
      dsimp only [e] at h <;> linarith only [h]
/-- The sum of two independent steps has a planar density. -/
theorem steps_pair_ac : Measure.AbsolutelyContinuous
    (Measure.map (fun z : ℂ × ℂ ↦ z.1 + z.2) (steps.prod steps)) volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  have hm : Measurable (fun z : ℂ × ℂ ↦ z.1 + z.2) := by fun_prop
  rw [Measure.map_apply hm hs, measure_eq_zero_iff_ae_notMem]
  let t : Set (ℝ × ℝ) := (Complex.measurableEquivRealProd.symm ⁻¹' s) ∩ regular
  have ht : volume t = 0 := measure_mono_null inter_subset_left
    (Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.preimage_null hs0)
  have him (ε : ℝ) : volume (branch ε '' t) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((branch_diff ε).mono inter_subset_right) ht
  have hAvoid (ε : ℝ) : ∀ᵐ z ∂steps.prod steps, (z.1.re, z.2.re) ∉ branch ε '' t :=
    pairRe_qmp.ae (measure_eq_zero_iff_ae_notMem.mp (him ε))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae steps_unit,
    Measure.quasiMeasurePreserving_snd.ae steps_unit, pairRe_qmp.ae ae_distinct_re,
    hAvoid 1, hAvoid (-1)] with z hz1 hz2 hz h1 h2
  intro hsum
  obtain ⟨hr, hbr⟩ := recover hz1 hz2 hz.1 hz.2
  have hzt : Complex.measurableEquivRealProd (z.1 + z.2) ∈ t := by
    refine ⟨?_, hr⟩
    change Complex.measurableEquivRealProd.symm (Complex.measurableEquivRealProd _) ∈ s
    rwa [MeasurableEquiv.symm_apply_apply]
  rcases hbr with hb | hb
  · exact h1 ⟨_, hzt, hb⟩
  · exact h2 ⟨_, hzt, hb⟩

end HNReg

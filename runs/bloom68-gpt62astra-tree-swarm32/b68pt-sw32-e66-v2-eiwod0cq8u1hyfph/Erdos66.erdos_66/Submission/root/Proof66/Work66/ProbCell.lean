import Submission.Proof66.Work66.ProbMGF

/-! Concentration for conditionally independent cells. The first coordinates (late states)
are exposed before summing conditionally independent functions of the early states. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal BigOperators

namespace E66.Prob

variable {Ω Υ I J : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ]

/-- The usual generating-function bound for an independent sum in `[0,d]`. -/
theorem sum_upper [Fintype I] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : I → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    {d : ℝ} (hd : 0 < d) (hb : ∀ i x, 0 ≤ X i x ∧ X i x ≤ d) (t u : ℝ) (ht : 0 ≤ t) :
    μ.real {x | u ≤ ∑ i, X i x} ≤
      Real.exp ((-t * u + (Real.exp t - 1) * ∑ i, ∫ x, X i x ∂μ) / d) := by
  have H := Erdos66.prob_sum_ge_le_exp μ (fun i x ↦ X i x / d) (fun i ↦ (hm i).div_const d)
    (hi.comp (fun _ z ↦ z / d) (fun _ ↦ measurable_id.div_const d))
    (fun i x ↦ ⟨div_nonneg (hb i x).1 hd.le, (div_le_one hd).2 (hb i x).2⟩) t (u / d) ht
  simp only [← Finset.sum_div, div_le_div_iff_of_pos_right hd, integral_div] at H
  convert H using 2
  ring

/-- Lower-tail version of `sum_upper`. -/
theorem sum_lower [Fintype I] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : I → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    {d : ℝ} (hd : 0 < d) (hb : ∀ i x, 0 ≤ X i x ∧ X i x ≤ d) (t u : ℝ) (ht : t ≤ 0) :
    μ.real {x | ∑ i, X i x ≤ u} ≤
      Real.exp ((-t * u + (Real.exp t - 1) * ∑ i, ∫ x, X i x ∂μ) / d) := by
  have H := Erdos66.prob_sum_le_le_exp μ (fun i x ↦ X i x / d) (fun i ↦ (hm i).div_const d)
    (hi.comp (fun _ z ↦ z / d) (fun _ ↦ measurable_id.div_const d))
    (fun i x ↦ ⟨div_nonneg (hb i x).1 hd.le, (div_le_one hd).2 (hb i x).2⟩) t (u / d) ht
  simp only [← Finset.sum_div, div_le_div_iff_of_pos_right hd, integral_div] at H
  convert H using 2
  ring

/-- Fubini's estimate with exceptional first coordinates. -/
lemma measureReal_prod_exc (μ : Measure Ω) (ν : Measure Υ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set (Ω × Υ)} {bad : Set Ω} {v : ℝ}
    (hA : MeasurableSet A) (hbad : MeasurableSet bad) (hv : 0 ≤ v)
    (hslice : ∀ x ∉ bad, ν.real (Prod.mk x ⁻¹' A) ≤ v) :
    (μ.prod ν).real A ≤ μ.real bad + v := by
  classical
  let B : Set (Ω × Υ) := bad ×ˢ Set.univ
  have hB : MeasurableSet B := hbad.prod MeasurableSet.univ
  have hmass : (μ.prod ν) (A \ B) ≤ ENNReal.ofReal v := by
    rw [Measure.prod_apply (hA.diff hB)]
    calc
      ∫⁻ x, ν (Prod.mk x ⁻¹' (A \ B)) ∂μ ≤ ∫⁻ _, ENNReal.ofReal v ∂μ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ bad
        · have : Prod.mk x ⁻¹' (A \ B) = ∅ := by aesop (add simp [B])
          simp [this]
        · have : ν (Prod.mk x ⁻¹' A) ≤ ENNReal.ofReal v := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
            exact ENNReal.ofReal_le_ofReal (hslice x hx)
          exact (measure_mono (preimage_mono sdiff_subset)).trans this
      _ = _ := by simp
  calc
    (μ.prod ν).real A ≤ (μ.prod ν).real (B ∪ (A \ B)) := measureReal_mono (by aesop)
    _ ≤ (μ.prod ν).real B + (μ.prod ν).real (A \ B) := measureReal_union_le _ _
    _ ≤ μ.real bad + v := by
      rw [show (μ.prod ν).real B = μ.real bad by simp [B, measureReal_prod_prod]]
      gcongr
      simpa [measureReal_def, ENNReal.toReal_ofReal hv] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass

/-- Conditional concentration at a deterministic upper estimate on the conditional means. -/
theorem cond_sum_upper [Fintype I] (μ : Measure Ω) (ν : Measure Υ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : I → Ω × Υ → ℝ) (hm : ∀ i, Measurable (F i))
    (hi : ∀ x, iIndepFun (fun i y ↦ F i (x, y)) ν)
    {d : ℝ} (hd : 0 < d) (hb : ∀ i e, 0 ≤ F i e ∧ F i e ≤ d)
    {bad : Set Ω} (hbad : MeasurableSet bad) {K M t : ℝ} (ht : 0 ≤ t)
    (hmean : ∀ x ∉ bad, (∑ i, ∫ y, F i (x,y) ∂ν) ≤ M) :
    (μ.prod ν).real {e | K ≤ ∑ i, F i e} ≤ μ.real bad +
      Real.exp ((-t * K + (Real.exp t - 1) * M) / d) := by
  refine measureReal_prod_exc μ ν (measurableSet_le measurable_const (Finset.measurable_fun_sum _
    fun i _ ↦ hm i)) hbad (Real.exp_pos _).le ?_
  intro x hx
  refine (sum_upper ν (fun i y ↦ F i (x,y)) (fun i ↦ (hm i).comp measurable_prodMk_left)
    (hi x) hd (fun i y ↦ hb i (x,y)) t K ht).trans ?_
  have : 0 ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  gcongr
  exact hmean x hx

/-- Lower-tail version of `cond_sum_upper`. -/
theorem cond_sum_lower [Fintype I] (μ : Measure Ω) (ν : Measure Υ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : I → Ω × Υ → ℝ) (hm : ∀ i, Measurable (F i))
    (hi : ∀ x, iIndepFun (fun i y ↦ F i (x, y)) ν)
    {d : ℝ} (hd : 0 < d) (hb : ∀ i e, 0 ≤ F i e ∧ F i e ≤ d)
    {bad : Set Ω} (hbad : MeasurableSet bad) {K M t : ℝ} (ht : t ≤ 0)
    (hmean : ∀ x ∉ bad, M ≤ ∑ i, ∫ y, F i (x,y) ∂ν) :
    (μ.prod ν).real {e | ∑ i, F i e ≤ K} ≤ μ.real bad +
      Real.exp ((-t * K + (Real.exp t - 1) * M) / d) := by
  refine measureReal_prod_exc μ ν (measurableSet_le (Finset.measurable_fun_sum _
    (fun i _ ↦ hm i)) measurable_const) hbad (Real.exp_pos _).le ?_
  intro x hx
  refine (sum_lower ν (fun i y ↦ F i (x,y)) (fun i ↦ (hm i).comp measurable_prodMk_left)
    (hi x) hd (fun i y ↦ hb i (x,y)) t K ht).trans ?_
  have : Real.exp t - 1 ≤ 0 := sub_nonpos.2 (Real.exp_le_one_iff.2 ht)
  exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonpos_left (hmean x hx) this) _) hd.le)

/-- Expose the late-cell coordinates first. Each early-cell contribution `F i` has
range `[0,d]`. The total mean of the early-cell contributions, conditional on all late
cells, decomposes as a sum of independently varying late-cell contributions `G j` in
`[0,b]`. The threshold `M` is used only to split these two upper tails. -/
theorem two_stage_upper [Fintype I] [Fintype J] (μ : Measure Ω) (ν : Measure Υ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : I → Ω × Υ → ℝ) (G : J → Ω → ℝ) (hf : ∀ i, Measurable (F i))
    (hg : ∀ j, Measurable (G j)) (hi : ∀ x, iIndepFun (fun i y ↦ F i (x, y)) ν)
    (hj : iIndepFun G μ) {d b K M t s : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hF : ∀ i v, 0 ≤ F i v ∧ F i v ≤ d) (hG : ∀ j x, 0 ≤ G j x ∧ G j x ≤ b)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (he : ∀ x, (∑ i, ∫ y, F i (x, y) ∂ν) = ∑ j, G j x) :
    (μ.prod ν).real {v | K ≤ ∑ i, F i v} ≤
      Real.exp ((-s * M + (Real.exp s - 1) * ∑ j, ∫ x, G j x ∂μ) / b) +
      Real.exp ((-t * K + (Real.exp t - 1) * M) / d) := by
  let bad : Set Ω := {x | M ≤ ∑ j, G j x}
  have hbad : MeasurableSet bad := measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ (fun j _ ↦ hg j))
  have H := cond_sum_upper μ ν F hf hi hd hF hbad (K := K) ht (by
    intro x hx
    exact (he x).le.trans (lt_of_not_ge hx).le)
  exact H.trans (add_le_add_left (sum_upper μ G hg hj hb hG s M hs) _)

/-- Lower-tail counterpart of `two_stage_upper`. -/
theorem two_stage_lower [Fintype I] [Fintype J] (μ : Measure Ω) (ν : Measure Υ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : I → Ω × Υ → ℝ) (G : J → Ω → ℝ) (hf : ∀ i, Measurable (F i))
    (hg : ∀ j, Measurable (G j)) (hi : ∀ x, iIndepFun (fun i y ↦ F i (x, y)) ν)
    (hj : iIndepFun G μ) {d b K M t s : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hF : ∀ i v, 0 ≤ F i v ∧ F i v ≤ d) (hG : ∀ j x, 0 ≤ G j x ∧ G j x ≤ b)
    (ht : t ≤ 0) (hs : s ≤ 0) (he : ∀ x, (∑ i, ∫ y, F i (x, y) ∂ν) = ∑ j, G j x) :
    (μ.prod ν).real {v | ∑ i, F i v ≤ K} ≤
      Real.exp ((-s * M + (Real.exp s - 1) * ∑ j, ∫ x, G j x ∂μ) / b) +
      Real.exp ((-t * K + (Real.exp t - 1) * M) / d) := by
  let bad : Set Ω := {x | (∑ j, G j x) ≤ M}
  have hbad : MeasurableSet bad := measurableSet_le
    (Finset.measurable_fun_sum _ (fun j _ ↦ hg j)) measurable_const
  have H := cond_sum_lower μ ν F hf hi hd hF hbad (K := K) ht (by
    intro x hx
    exact (lt_of_not_ge hx).le.trans (he x).ge)
  exact H.trans (add_le_add_left (sum_lower μ G hg hj hb hG s M hs) _)

end E66.Prob

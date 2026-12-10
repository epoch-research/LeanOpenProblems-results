import Mathlib

/-! Translation and tail lemmas connecting half-line Laplace averages with whole-line means. -/

open Filter Topology MeasureTheory

namespace PrimeGapResearch

lemma integral_halfline_translate (f k : ℝ → ℂ) (T : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), f t * k (t - T)) =
      ∫ v in Set.Ioi (-T), f (T + v) * k v := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  rw [← integral_add_left_eq_self
    ((Set.Ioi (0 : ℝ)).indicator (fun t ↦ f t * k (t - T))) T]
  apply integral_congr_ae
  filter_upwards [] with v
  by_cases hv : -T < v
  · simp [Set.indicator_of_mem, show (0 : ℝ) < T + v by linarith, hv]
  · simp [Set.indicator_of_notMem, show ¬ (0 : ℝ) < T + v by linarith, hv]

lemma translated_pairing_integrable {f k : ℝ → ℂ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ t, ‖f t‖ ≤ M) (hk : Integrable k) (T : ℝ) :
    Integrable (fun v ↦ f (T + v) * k v) :=
  hk.bdd_mul ((hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ hM (T + v))

lemma tendsto_negative_translated_pairing {f k : ℝ → ℂ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ t, ‖f t‖ ≤ M) (hk : Integrable k) :
    Tendsto (fun T : ℝ ↦ ∫ v in Set.Iic (-T), f (T + v) * k v) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun T v : ℝ ↦ (Set.Iic (-T)).indicator (fun v ↦ f (T + v) * k v) v)
    (f := fun _ : ℝ ↦ (0 : ℂ))
    (fun v ↦ M * ‖k v‖)
    (Filter.Eventually.of_forall fun T ↦
      (((hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable).mul
        hk.aestronglyMeasurable).indicator measurableSet_Iic)
    (Filter.Eventually.of_forall fun T ↦ Filter.Eventually.of_forall fun v ↦ ?_)
    (hk.norm.const_mul M)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  · simpa only [integral_indicator measurableSet_Iic, integral_zero] using hd
  · by_cases hv : v ≤ -T
    · simpa only [Set.mem_Iic, hv, Set.indicator_of_mem, norm_mul] using
        mul_le_mul_of_nonneg_right (hM (T + v)) (norm_nonneg (k v))
    · simp only [Set.mem_Iic, hv, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
      positivity
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (-v)] with T hT
    have hv : v ∉ Set.Iic (-T) := by simp only [Set.mem_Iic]; linarith
    simp [Set.indicator_of_notMem hv]

/-- For a bounded factor, deleting the translated negative half-line changes a mean by `o(1)`. -/
lemma tendsto_whole_pairing_of_halfline {f k : ℝ → ℂ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ t, ‖f t‖ ≤ M) (hk : Integrable k) {a : ℂ}
    (h : Tendsto (fun T : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), f t * k (t - T))
      atTop (𝓝 a)) :
    Tendsto (fun T : ℝ ↦ ∫ v : ℝ, f (T + v) * k v) atTop (𝓝 a) := by
  have hsum := (tendsto_negative_translated_pairing hf hM hk).add h
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [] with T
  rw [integral_halfline_translate]
  simpa only [Set.compl_Iic] using
    integral_add_compl (s := Set.Iic (-T)) measurableSet_Iic
      (translated_pairing_integrable hf hM hk T)

/-- A normalized kernel converts decay of the Laplace error into moving averages tending to one. -/
lemma moving_average_tendsto_one_of_halfline_error {u k : ℝ → ℝ}
    (hu : Measurable u) {M : ℝ} (hM : ∀ t, ‖u t‖ ≤ M)
    (hk : Integrable k) (hkone : (∫ v : ℝ, k v) = 1)
    (herror : Tendsto (fun T : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ),
      ((u t : ℂ) - 1) * (k (t - T) : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ ∫ v : ℝ, u (T + v) * k v) atTop (𝓝 1) := by
  have huc : Measurable (fun t ↦ (u t : ℂ)) := Complex.continuous_ofReal.measurable.comp hu
  have hucM : ∀ t, ‖(u t : ℂ)‖ ≤ M := fun t ↦ by simpa using hM t
  have heM : ∀ t, ‖(u t : ℂ) - 1‖ ≤ M + 1 := fun t ↦
    (norm_sub_le _ _).trans (by simpa using add_le_add_right (hucM t) 1)
  have hw := tendsto_whole_pairing_of_halfline (huc.sub measurable_const) heM hk.ofReal herror
  have heq (T : ℝ) : (∫ v : ℝ, ((u (T + v) : ℂ) - 1) * (k v : ℂ)) =
      (((∫ v : ℝ, u (T + v) * k v) : ℝ) : ℂ) - 1 := by
    have hki : Integrable (fun v ↦ (k v : ℂ)) := hk.ofReal
    have hprod : Integrable (fun v ↦ (u (T + v) : ℂ) * (k v : ℂ)) :=
      translated_pairing_integrable huc hucM hki T
    have hsplit := integral_sub hprod hki
    have hkcast : (∫ v : ℝ, (k v : ℂ)) = 1 := by
      rw [integral_complex_ofReal, hkone]
      norm_num
    have hpcast : (∫ v : ℝ, (u (T + v) : ℂ) * (k v : ℂ)) =
        (((∫ v : ℝ, u (T + v) * k v) : ℝ) : ℂ) := by
      simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]
    simpa only [sub_mul, one_mul, hkcast, hpcast] using hsplit
  change Tendsto (fun T : ℝ ↦ ∫ v : ℝ, ((u (T + v) : ℂ) - 1) * (k v : ℂ))
    atTop (𝓝 0) at hw
  simp_rw [heq] at hw
  have hadd := hw.add_const 1
  simp only [zero_add, sub_add_cancel] at hadd
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.one_re] using
    Complex.continuous_re.continuousAt.tendsto.comp hadd

end PrimeGapResearch

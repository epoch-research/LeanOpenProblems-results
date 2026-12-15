import Submission.HighFrequency

/-!
# The endpoint of the logarithmic divisor distribution

The asymptotic for the number of divisors below a power of `N` gives a
weighted endpoint asymptotic for all continuously differentiable tests.
-/

noncomputable section
open Filter Finset Polynomial Real MeasureTheory
open scoped Topology

namespace Erdos975

def logScale (N d : ℕ) : ℝ := log d / log N

def cutCDF (f : ℤ[X]) (N : ℕ) (t : ℝ) : ℝ :=
  smallSum f (fun _ => shrink t N) N / scale N

variable {f : ℤ[X]} {c t : ℝ} {N d : ℕ}

lemma le_shrink (hN : 0 < log N) (hd : 0 < d) :
    d ≤ shrink t N ↔ logScale N d ≤ t := by
  rw [shrink,Nat.le_floor_iff (exp_pos _).le,← log_le_iff_le_exp (Nat.cast_pos.mpr hd),
    logScale,div_le_iff₀ hN]

private lemma shrink_le_self (ht : t ≤ 1) (hN : 0 < N) : shrink t N ≤ N := by
  have hle : exp (t * log N) ≤ exp (log N) :=
    exp_le_exp.mpr (mul_le_of_le_one_left (log_natCast_nonneg N) ht)
  rw [exp_log (Nat.cast_pos.mpr hN)] at hle
  exact Nat.floor_le_of_le hle

private lemma shrink_log_limit (ht : 0 < t) :
    Tendsto (fun N : ℕ => log (shrink t N) / log N) atTop (𝓝 t) := by
  have h := (shrink_atTop ht).eventually_gt_atTop 0
  have h₁ : Tendsto (fun N : ℕ => t - log 2 / log N) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub
      ((tendsto_const_nhds (x := log 2)).div_atTop log_N_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds ?_ ?_
  · filter_upwards [log_N_atTop.eventually_gt_atTop 0] with N hN
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hN]
    exact log_shrink ht N
  · filter_upwards [h,log_N_atTop.eventually_gt_atTop 0] with N hN hN'
    rw [div_le_iff₀ hN',log_le_iff_le_exp (Nat.cast_pos.mpr hN)]
    exact Nat.floor_le (exp_pos _).le

lemma shrink_log_roots (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c)) (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => logRoots f (shrink t N) / log N) atTop (𝓝 (c*t)) := by
  rcases ht.eq_or_lt with h|h
  · subst t
    simpa [shrink] using (tendsto_const_nhds (x := logRoots f 1)).div_atTop log_N_atTop
  have h₁ := (tendsto_logRoots f hm).comp (shrink_atTop h)
  refine (h₁.mul (shrink_log_limit h)).congr' ?_
  filter_upwards [(log_N_atTop.comp (shrink_atTop h)).eventually_ne_atTop 0] with n hn
  exact div_mul_div_cancel₀ hn

lemma cutCDF_mono (f : ℤ[X]) (N : ℕ) : Monotone (cutCDF f N) := by
  intro t u h
  exact div_le_div_of_nonneg_right (smallSum_mono (fun _ => Nat.floor_mono
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (log_natCast_nonneg N)))) N) (scale_nonneg _)

theorem cutCDF_tendsto (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c))
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun N => cutCDF f N t) atTop (𝓝 (c*t)) := by
  obtain ⟨C,hC⟩ := smallSum_lower_cut f hpos
  have hl : Tendsto (fun N : ℕ => N * logRoots f (shrink t N) / scale N) atTop (𝓝 (c*t)) := by
    refine (shrink_log_roots hm ht.1).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn.ne')).symm
  have hr : Tendsto (fun N : ℕ => totalRoots f (shrink t N) / scale N) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => totalRoots f N / N) atTop (𝓝 c) := by
      simpa only [Function.comp_def, avg, Nat.floor_natCast, rhoFun_apply, totalRoots] using
        hm.comp tendsto_natCast_atTop_atTop
    have h' : Tendsto (fun n => totalRoots f n / scale n) atTop (𝓝 0) := by
      simpa only [scale,← div_div] using h.div_atTop log_N_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
    · exact Eventually.of_forall fun N => div_nonneg (by unfold totalRoots; positivity) (scale_nonneg N)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    apply div_le_div_of_nonneg_right _ (scale_nonneg _)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (shrink_le_self ht.2 hN))
      fun _ _ _ => Nat.cast_nonneg _
  have hlow := hl.sub (hr.const_mul C)
  have hupp := hl.add hr
  rw [mul_zero,sub_zero] at hlow
  rw [add_zero] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp (fun N => ?_) (fun N => ?_)
  · rw [← mul_div_assoc,← sub_div]
    exact div_le_div_of_nonneg_right
      (hC N _ _ (fun _ _ => le_rfl) (fun _ _ => min_le_right ..)) (scale_nonneg _)
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (smallSum_upper f _ N _ fun _ _ => le_rfl) (scale_nonneg _)

/-- Logarithmically scaled divisor sum with test `w`. -/
def testSum (f : ℤ[X]) (N : ℕ) (w : ℝ → ℝ) : ℝ :=
  (∑ n ∈ Iic N, ∑ d ∈ (polyVal f n).divisors, w (logScale N d)) / scale N

def prefixTest (f : ℤ[X]) (N : ℕ) (w : ℝ → ℝ) : ℝ :=
  (∑ n ∈ Iic N, ∑ d ∈ (polyVal f n).divisors with d ≤ N, w (logScale N d)) / scale N

private def smallPairs (f : ℤ[X]) (N : ℕ) :=
  (Iic N).sigma (fun n => (polyVal f n).divisors.filter (· ≤ N))

private lemma prefixTest_eq (f : ℤ[X]) (N : ℕ) (w : ℝ → ℝ) :
    prefixTest f N w = (∑ p ∈ smallPairs f N, w (logScale N p.2)) / scale N := by
  rw [smallPairs,sum_sigma]; rfl

private lemma logScale_mem {p : (_n : ℕ) × ℕ} (hN : 0 < log N) (hp : p ∈ smallPairs f N) :
    1 - logScale N p.2 ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hp,hpN⟩ := mem_filter.mp (mem_sigma.mp hp).2
  obtain h : 0 < p.2 := Nat.pos_of_mem_divisors hp
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hN).mpr
    (by simpa using log_le_log (Nat.cast_pos.mpr h) (Nat.cast_le.mpr hpN))),
    sub_le_self _ (div_nonneg (log_natCast_nonneg _) hN.le)⟩

private lemma cutCDF_sum (hN : 0 < log N) (hN' : 0 < N) (f : ℤ[X]) (w : ℝ → ℝ)
    (ht : 0 ≤ t) :
    cutCDF f N (1-t) * w t = (∑ p ∈ smallPairs f N,
      {x : ℝ | x ≤ 1-logScale N p.2}.indicator w t) / scale N := by
  rw [cutCDF,div_mul_eq_mul_div, smallSum,sum_mul,smallPairs,sum_sigma]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  rw [smallDiv,← nsmul_eq_mul,← sum_const,sum_filter,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq]
  have h : t ≤ 1-logScale N d ↔ d ≤ shrink (1-t) N := by
    rw [le_shrink hN (Nat.pos_of_mem_divisors hd)]; constructor <;> intro <;> linarith
  simp only [h]
  by_cases hd' : d ≤ N
  · simp [hd']
  · simp [hd',show ¬d ≤ shrink (1-t) N from
      fun he => hd' (he.trans (shrink_le_self (sub_le_self _ ht) hN'))]

private lemma endpoint_integral (hN : 0 < log N) (hN' : 0 < N) (f : ℤ[X])
    {w w' : ℝ → ℝ} (hc : Continuous w') (hw : ∀ t, HasDerivAt w (w' t) t) :
    prefixTest f N (fun x => w (1-x)) = cutCDF f N 1 * w 0 +
      ∫ t in (0:ℝ)..1, cutCDF f N (1-t) * w' t := by
  let F (p : (_n : ℕ) × ℕ) := {x : ℝ | x ≤ 1-logScale N p.2}.indicator w'
  have hi (p : (_n : ℕ) × ℕ) : IntervalIntegrable (F p) volume 0 1 := by
    rw [intervalIntegrable_iff]
    exact (hc.integrableOn_uIcc.mono_set Set.uIoc_subset_uIcc).indicator measurableSet_Iic
  have he (p) (hp : p ∈ smallPairs f N) : (∫ t in (0:ℝ)..1, F p t) =
      w (1-logScale N p.2) - w 0 := by
    unfold F
    rw [intervalIntegral.integral_indicator (logScale_mem hN hp)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hw t) (hc.intervalIntegrable ..)
  have he₀ : cutCDF f N 1 * w 0 = (∑ _p ∈ smallPairs f N, w 0) / scale N := by
    have h := cutCDF_sum hN hN' f w le_rfl
    rw [sub_zero] at h
    rw [h]
    congr 1
    exact sum_congr rfl (fun p hp => Set.indicator_of_mem (a := 0) (s := {x : ℝ | x ≤ 1-logScale N p.2}) (logScale_mem hN hp).1 w)
  have he₁ : (∫ t in (0:ℝ)..1, cutCDF f N (1-t) * w' t) =
      ∫ t in (0:ℝ)..1, (∑ p ∈ smallPairs f N, F p t) / scale N := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact cutCDF_sum hN hN' f w' ht.1
  rw [prefixTest_eq,he₀,he₁,intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (fun p _ => hi p),← add_div,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun p hp => by rw [he p hp,add_sub_cancel]

private lemma tendsto_endpoint_integral (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c))
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) {v : ℝ → ℝ} (hv : Continuous v) :
    Tendsto (fun N => ∫ t in (0:ℝ)..1, cutCDF f N (1-t) * v t) atTop
      (𝓝 (∫ t in (0:ℝ)..1, (c * (1-t)) * v t)) := by
  obtain ⟨B,hB⟩ := (cutCDF_tendsto hm hpos (Set.right_mem_Icc.mpr zero_le_one)).bddAbove_range
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t => B * |v t|)
  · refine Eventually.of_forall fun N => Measurable.aestronglyMeasurable ?_
    exact ((cutCDF_mono f N).measurable.comp (measurable_const.sub measurable_id)).mul hv.measurable
  · refine Eventually.of_forall fun N => Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h₁ : 0 ≤ cutCDF f N (1-t) := div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (scale_nonneg _)
    have h₂ := cutCDF_mono f N (sub_le_self (1:ℝ) ht.1.le)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h₁]
    exact mul_le_mul_of_nonneg_right (h₂.trans (hB ⟨N,rfl⟩)) (abs_nonneg _)
  · exact (continuous_const.mul hv.abs).intervalIntegrable ..
  · refine Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact (cutCDF_tendsto hm hpos ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1.le⟩).mul_const _

private lemma reversed_prefix (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c))
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) {w w' : ℝ → ℝ}
    (hc : Continuous w') (hw : ∀ t, HasDerivAt w (w' t) t) :
    Tendsto (fun N => prefixTest f N (fun t => w (1-t))) atTop (𝓝 (c * ∫ t in (0:ℝ)..1, w t)) := by
  have h₁ := (cutCDF_tendsto hm hpos (Set.right_mem_Icc.mpr zero_le_one)).mul_const (w 0)
  have h₂ := h₁.add (tendsto_endpoint_integral hm hpos hc)
  have hg (t : ℝ) : HasDerivAt (fun s : ℝ => c * (1-s)) (-c) t := by
    simpa using ((hasDerivAt_id' t).const_sub 1).const_mul c
  have he : c * 1 * w 0 + (∫ t in (0:ℝ)..1, (c * (1-t)) * w' t) =
      c * ∫ t in (0:ℝ)..1, w t := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
      (u := fun t => c * (1-t)) (u' := fun _ => -c) (v := w) (v' := w')
      (fun t _ => hg t) (fun t _ => hw t) (continuous_const.intervalIntegrable ..) (hc.intervalIntegrable ..)
    rw [h,intervalIntegral.integral_const_mul]; ring
  rw [he] at h₂
  exact h₂.congr' ((log_N_atTop.eventually_gt_atTop 0).and (eventually_gt_atTop 0) |>.mono
    fun _ h => (endpoint_integral h.1 h.2 f hc hw).symm)

/-- All smooth tests of `log d / log N` see the uniform density `c`
when the divisor is constrained by `d ≤ N`. -/
theorem prefixTest_tendsto (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c))
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) {w w' : ℝ → ℝ}
    (hc : Continuous w') (hw : ∀ t, HasDerivAt w (w' t) t) :
    Tendsto (fun N => prefixTest f N w) atTop (𝓝 (c * ∫ t in (0:ℝ)..1, w t)) := by
  have h : ∀ t, HasDerivAt (fun x => w (1-x)) (w' (1-t) * (-1)) t := fun t =>
    (hw (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)
  have h' : Continuous (fun t => w' (1-t) * (-1)) := by fun_prop
  simpa only [sub_sub_cancel,intervalIntegral.integral_comp_sub_left w,sub_self,sub_zero]
    using reversed_prefix hm hpos h' h

end Erdos975

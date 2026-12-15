import Submission.LogSlope

/-!
# A high-frequency obstruction to failure of simultaneous primality

We allow a general distribution of log-slopes, including a single log-slope.
Failure forces a nonvanishing oscillatory tail of the squared prime Dirichlet
polynomial. Both the upper frequency bound and the allowed translation are
explicit and depend on the scale of the prime band.
-/

noncomputable section
namespace Erdos972.Spectral
open MeasureTheory Filter
open scoped Topology

variable {B T N : ℕ} {C H s M : ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ]

def average (B T : ℕ) (H s : ℝ) := ∫ x, F B T H (x-s) ∂μ

def cosine (s t : ℝ) := ∫ x, Real.cos (t*(x-s)) ∂μ

@[fun_prop] lemma continuous_cosine (s : ℝ) : Continuous (cosine μ s) := by
  refine continuous_of_dominated (F := fun t x : ℝ => Real.cos (t*(x-s)))
    (fun _ => Continuous.aestronglyMeasurable (by fun_prop)) ?_ (integrable_const 1) ?_
  · intro t
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  · filter_upwards with x
    fun_prop

lemma abs_cosine_le (s t : ℝ) : |cosine μ s t| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x : ℝ => Real.cos (t*(x-s))) (C := 1) (by
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _)
  simpa [Real.norm_eq_abs,cosine] using h

private lemma cosine_delta {t : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |cosine μ s t - cosine μ 0 t| ≤ t*s := by
  have hi (b : ℝ) : Integrable (fun x : ℝ => Real.cos (t*(x-b))) μ := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  unfold cosine
  rw [← integral_sub (hi s) (hi 0), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := t*s) ?_).trans (by simp)
  filter_upwards with x
  rw [Real.norm_eq_abs]
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [show t*(x-s) - t*(x-0) = -(t*s) by ring, abs_neg, abs_of_nonneg (mul_nonneg ht hs)]

lemma F_int (B : ℕ) (hT : 0 < T) (hH : 0 ≤ H) (s : ℝ) :
    Integrable (fun x => F B T H (x-s)) μ := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) ((4*B)^2 * H) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (F_nonneg B T hH _)]
  exact F_le hT hH _

def signal (B T : ℕ) (H s t : ℝ) := (1-t/H) * (energy B T t * cosine μ s t)

@[fun_prop] lemma continuous_signal (B T : ℕ) (H s : ℝ) : Continuous (signal μ B T H s) := by
  unfold signal
  fun_prop

lemma average_integral (B : ℕ) (hT : 0 < T) (hH : 0 < H) (s : ℝ) :
    average μ B T H s = ∫ t in (0:ℝ)..H, signal μ B T H s t := by
  let f (x t : ℝ) := (1-t/H) * (energy B T t * Real.cos (t*(x-s)))
  have hi : Integrable (Function.uncurry f) (μ.prod (volume.restrict (Set.Ioc 0 H))) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by unfold Function.uncurry f; fun_prop))
      ((4*(B:ℝ))^2) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with z hz
    have h : 0 ≤ 1-z.2/H := sub_nonneg.mpr ((div_le_one hH).mpr hz.2)
    unfold Function.uncurry f
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h, abs_of_nonneg (energy_nonneg _ _ _)]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (energy_nonneg B T z.2) (Real.abs_cos_le_one _)) h).trans ?_
    exact (mul_le_of_le_one_left (energy_nonneg B T z.2)
      (sub_le_self _ (div_nonneg hz.1.le hH.le))).trans (energy_le hT _)
  unfold average
  simp_rw [F_integral B T hH, intervalIntegral.integral_of_le hH.le]
  rw [integral_integral_swap hi]
  simp_rw [f, integral_const_mul]
  rfl

private lemma average_bad (hB : 0 < B) (hT : 0 < T) (hb : ∀ᵐ x ∂μ, bad T x) :
    4 * average μ B T (16*scale B T) (shift B T) ≤
      average μ B T (scale B T) (shift B T) + average μ B T (scale B T) 0 := by
  have h := scale_pos hB hT
  have hi := F_int μ B hT h.le
  unfold average
  rw [← integral_const_mul, ← integral_add (hi _) (hi _)]
  refine integral_mono_ae ((F_int μ B hT (by positivity : 0 ≤ 16*scale B T) _).const_mul _)
    ((hi _).add (hi _)) ?_
  filter_upwards [hb] with x hx
  rw [sub_zero]
  exact F_bad hB hT hx

/-- Frequency tail above `M`, with phase displacement `s`. -/
def tail (B T : ℕ) (M H s : ℝ) := ∫ t in M..H, signal μ B T H s t

def low (B T : ℕ) (M : ℝ) := ∫ t in (0:ℝ)..M, energy B T t * cosine μ 0 t

lemma low_error (B : ℕ) (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ s) (hs' : H*s ≤ 16*Real.pi)
    (hM : 0 ≤ M) :
    |average μ B T H s - tail μ B T M H s - low μ B T M| ≤
      (4*B)^2 * (1+16*Real.pi)*M^2/H := by
  unfold tail low
  rw [average_integral μ B hT hH,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_signal μ B T H s).intervalIntegrable 0 M)
      ((continuous_signal μ B T H s).intervalIntegrable M H), add_sub_cancel_right,
    ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (4*B)^2 * ((1+16*Real.pi)*M/H)) ?_).trans ?_
  · rw [Set.uIoc_of_le hM]
    intro t ht
    have ht' : 0 ≤ t := ht.1.le
    rw [Real.norm_eq_abs, signal, show (1-t/H) * (energy B T t * cosine μ s t) -
      energy B T t * cosine μ 0 t = energy B T t * ((cosine μ s t - cosine μ 0 t) -
      t/H * cosine μ s t) by ring, abs_mul, abs_of_nonneg (energy_nonneg _ _ _)]
    refine mul_le_mul (energy_le hT _) ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_of_nonneg (div_nonneg ht' hH.le)]
    have h₁ := cosine_delta μ ht' hs
    have h₂ := mul_le_of_le_one_right (div_nonneg ht' hH.le) (abs_cosine_le μ s t)
    apply (add_le_add h₁ h₂).trans
    rw [le_div_iff₀ hH, add_mul, div_mul_cancel₀ _ hH.ne']
    linarith only [ht.2, mul_le_mul_of_nonneg_left hs' ht',
      mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le]
  · rw [sub_zero, abs_of_nonneg hM]; exact le_of_eq (by ring)

def response (B T : ℕ) := 4 * average μ B T (16*scale B T) (shift B T) -
  average μ B T (scale B T) (shift B T) - average μ B T (scale B T) 0

omit [IsProbabilityMeasure μ] in
/-- Either the contrast is uniformly positive on average or a tail integral is large. -/
theorem response_or_tail (hB : 0 < B) (h : C + 3 ≤ Real.log B) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : Measure ℝ, ∀ [IsProbabilityMeasure ν],
      (∀ᵐ x ∂ν, x ∈ Set.Icc 0 C) → ∀ M ≥ (0:ℝ), ∀ᶠ T : ℕ in atTop,
      c ≤ response ν B T ∨
      ∃ H s : ℝ, M ≤ H ∧ H ≤ 16*scale B T ∧ 0 ≤ s ∧ H*s ≤ 16*Real.pi ∧
        c ≤ |tail ν B T M H s| := by
  obtain ⟨d,hd,hfixed⟩ := fixed_lower hB h hC
  let c := d/16
  have hcp : 0 < c := by unfold c; positivity
  refine ⟨c,hcp,fun μ _ hc M hM => ?_⟩
  let A := (4*(B:ℝ))^2 * (1+16*Real.pi)*M^2
  let J := max (max 1 M) (A/c)
  have hJ : 1 ≤ J := le_trans (le_max_left ..) (le_max_left ..)
  have hMJ : M ≤ J := le_trans (le_max_right ..) (le_max_left ..)
  have hJ₀ : 0 < J := by linarith
  have ht : Tendsto (scale B) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop
    (show (0:ℝ) < 4*Real.pi*B by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop J), hfixed J hJ,
    eventually_gt_atTop 0] with T hTJ hF hT
  have hz := scale_pos hB hT
  have hJ' : J ≤ 16*scale B T := by linarith
  have hlow : d ≤ average μ B T J 0 := by
    have ha := integral_mono_ae (integrable_const (μ := μ) d) (F_int μ B hT hJ₀.le 0) (by
      filter_upwards [hc] with x hx
      rw [sub_zero]
      exact hF x hx)
    simpa [average] using ha
  refine or_iff_not_imp_right.mpr fun hf => ?_
  push Not at hf
  have hdif : ∀ H s : ℝ, J ≤ H → H ≤ 16*scale B T → 0 ≤ s → H*s ≤ 16*Real.pi →
      |average μ B T H s - low μ B T M| ≤ 2*c := by
    intro H s h₁ h₂ h₃ h₄
    have hH₀ := hJ₀.trans_le h₁
    have hAH : A/c ≤ H := le_trans (le_max_right ..) h₁
    have hA : A/H ≤ c := by
      rw [div_le_iff₀ hH₀, mul_comm]
      exact (div_le_iff₀ hcp).mp hAH
    have hx := (low_error μ B hT hH₀ h₃ h₄ hM).trans hA
    have hy := hf H s (hMJ.trans h₁) h₂ h₃ h₄
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hx).1, (abs_le.mp hx).2,
      (abs_lt.mp hy).1,(abs_lt.mp hy).2])
  have h₁ := hdif J 0 le_rfl hJ' le_rfl (by rw [mul_zero]; positivity)
  have h₂ := hdif _ 0 hTJ (by linarith) le_rfl (by rw [mul_zero]; positivity)
  have h₃ := hdif _ _ hTJ (by linarith) (shift_pos hB hT).le (by
    rw [shift_eq hB hT]; linarith [Real.pi_pos])
  have h₄ := hdif _ _ hJ' le_rfl (shift_pos hB hT).le (by rw [mul_assoc, shift_eq hB hT])
  unfold response
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2,(abs_le.mp h₃).2,(abs_le.mp h₄).1,
    hlow,hd,show c = d/16 from rfl]

/-- Any probability law on log-slopes with uniformly eventual failure must detect
nonvanishing oscillatory mass arbitrarily far out in the Mellin spectrum. -/
theorem tail_obstruction (hB : 0 < B) (h : C + 3 ≤ Real.log B) (hC : 0 ≤ C)
    (hc : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 C) (hb : ∀ᵐ x ∂μ, bad N x) :
    ∃ c : ℝ, 0 < c ∧ ∀ M ≥ (0:ℝ), ∀ᶠ T : ℕ in atTop,
      ∃ H s : ℝ, M ≤ H ∧ H ≤ 16*scale B T ∧ 0 ≤ s ∧ H*s ≤ 16*Real.pi ∧
        c ≤ |tail μ B T M H s| := by
  obtain ⟨c,hc',hmain⟩ := response_or_tail hB h hC
  refine ⟨c,hc',fun M hM => ?_⟩
  filter_upwards [hmain μ hc M hM, eventually_ge_atTop N, eventually_gt_atTop 0]
    with T hT hN ht
  refine hT.resolve_left ?_
  have hhigh := average_bad μ hB ht (by
    filter_upwards [hb] with x hx
    exact fun p hp => hx p (hN.trans hp))
  unfold response
  linarith

end Erdos972.Spectral

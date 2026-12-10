import Submission.TauberianSmoothing
import Submission.TauberianKernel

/-!
# Unsmoothing bounded slowly decreasing functions

Positive band-limited kernels upgrade their smoothed limits to a pointwise limit
for a bounded nonnegative function `a` satisfying
`a x ≤ exp (y - x) * a y` whenever `x ≤ y`.
This is the bounded version of the Tauberian argument needed for Chebyshev's psi.
-/

noncomputable section

open Filter MeasureTheory Set Complex
open scoped Topology FourierTransform

namespace Tauberian

/-- A translation average written with a fixed integration variable. -/
def average (K : BandlimitedKernel) (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u, K.time u * a (x + u)

lemma average_eq_integral (K : BandlimitedKernel) (a : ℝ → ℝ) (x : ℝ) :
    average K a x = ∫ t, a t * K.time (t - x) := by
  simpa only [average, add_sub_cancel_left, mul_comm] using
    integral_add_left_eq_self (fun t ↦ a t * K.time (t - x)) x

lemma integrable_average_integrand {a : ℝ → ℝ} {C : ℝ}
    (ha : Measurable a) (h0 : ∀ t, 0 ≤ a t) (hC : ∀ t, a t ≤ C)
    (K : BandlimitedKernel) (x : ℝ) :
    Integrable (fun u ↦ K.time u * a (x + u)) := by
  exact K.time_integrable.mul_bdd (ha.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun u ↦ by simpa only [Real.norm_of_nonneg (h0 _)] using hC (x + u))

/-- Forward averages give an upper bound on a slowly decreasing function. -/
lemma le_forward_average {a : ℝ → ℝ} {C : ℝ}
    (ha : Measurable a) (h0 : ∀ t, 0 ≤ a t) (hC : ∀ t, a t ≤ C)
    (hs : ∀ x y : ℝ, x ≤ y → a x ≤ Real.exp (y - x) * a y)
    (K : BandlimitedKernel) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    a x - average K a (x + h) ≤
      C * (Real.exp (2 * h) - 1) + C * ∫ u in (Icc (-h) h)ᶜ, K.time u := by
  let D := C * (Real.exp (2 * h) - 1)
  have hC0 : 0 ≤ C := (h0 0).trans (hC 0)
  have he : 0 ≤ Real.exp (2 * h) - 1 := by
    have := Real.one_le_exp_iff.mpr (show 0 ≤ 2 * h by positivity)
    linarith
  have hD : 0 ≤ D := mul_nonneg hC0 he
  have hlocal {u : ℝ} (hu : u ∈ Icc (-h) h) : a x - a (x + h + u) ≤ D := by
    have H := hs x (x + h + u) (by linarith [hu.1])
    have He : Real.exp ((x + h + u) - x) ≤ Real.exp (2 * h) :=
      Real.exp_le_exp.mpr (by linarith [hu.2])
    have H' := H.trans (mul_le_mul_of_nonneg_right He (h0 _))
    calc
      a x - a (x + h + u) ≤ (Real.exp (2 * h) - 1) * a (x + h + u) := by nlinarith
      _ ≤ (Real.exp (2 * h) - 1) * C := mul_le_mul_of_nonneg_left (hC _) he
      _ = D := mul_comm _ _
  have hp (u : ℝ) :
      K.time u * (a x - a (x + h + u)) ≤
        D * K.time u + C * ((Icc (-h) h)ᶜ).indicator K.time u := by
    by_cases hu : u ∈ Icc (-h) h
    · rw [indicator_of_notMem (show u ∉ (Icc (-h) h)ᶜ from not_not.mpr hu), mul_zero, add_zero]
      simpa only [mul_comm D] using mul_le_mul_of_nonneg_left (hlocal hu) (K.nonneg u)
    · rw [indicator_of_mem (show u ∈ (Icc (-h) h)ᶜ from hu)]
      have Hd : a x - a (x + h + u) ≤ C := by linarith [hC x, h0 (x + h + u)]
      have := mul_le_mul_of_nonneg_left Hd (K.nonneg u)
      nlinarith [mul_nonneg hD (K.nonneg u)]
  have hi := integrable_average_integrand ha h0 hC K (x + h)
  have ht := K.time_integrable.indicator (s := (Icc (-h) h)ᶜ) measurableSet_Icc.compl
  have hl : Integrable (fun u ↦ K.time u * (a x - a (x + h + u))) := by
    simp_rw [mul_sub]
    exact (K.time_integrable.mul_const (a x)).sub hi
  have H := integral_mono hl ((K.time_integrable.const_mul D).add (ht.const_mul C)) hp
  simp_rw [Pi.add_apply, mul_sub] at H
  rw [integral_sub (K.time_integrable.mul_const (a x)) hi, integral_mul_const,
    K.mass_one, one_mul, integral_add (K.time_integrable.const_mul D) (ht.const_mul C),
    integral_const_mul, integral_const_mul, integral_indicator measurableSet_Icc.compl,
    K.mass_one, mul_one] at H
  exact H

/-- Backward averages give a lower bound on a slowly decreasing function. -/
lemma backward_average_le {a : ℝ → ℝ} {C : ℝ}
    (ha : Measurable a) (h0 : ∀ t, 0 ≤ a t) (hC : ∀ t, a t ≤ C)
    (hs : ∀ x y : ℝ, x ≤ y → a x ≤ Real.exp (y - x) * a y)
    (K : BandlimitedKernel) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    average K a (x - h) - a x ≤
      C * (Real.exp (2 * h) - 1) + C * ∫ u in (Icc (-h) h)ᶜ, K.time u := by
  let D := C * (Real.exp (2 * h) - 1)
  have hC0 : 0 ≤ C := (h0 0).trans (hC 0)
  have he : 0 ≤ Real.exp (2 * h) - 1 := by
    have := Real.one_le_exp_iff.mpr (show 0 ≤ 2 * h by positivity)
    linarith
  have hD : 0 ≤ D := mul_nonneg hC0 he
  have hlocal {u : ℝ} (hu : u ∈ Icc (-h) h) : a (x - h + u) - a x ≤ D := by
    have H := hs (x - h + u) x (by linarith [hu.2])
    have He : Real.exp (x - (x - h + u)) ≤ Real.exp (2 * h) :=
      Real.exp_le_exp.mpr (by linarith [hu.1])
    have H' := H.trans (mul_le_mul_of_nonneg_right He (h0 _))
    calc
      a (x - h + u) - a x ≤ (Real.exp (2 * h) - 1) * a x := by nlinarith
      _ ≤ (Real.exp (2 * h) - 1) * C := mul_le_mul_of_nonneg_left (hC _) he
      _ = D := mul_comm _ _
  have hp (u : ℝ) :
      K.time u * (a (x - h + u) - a x) ≤
        D * K.time u + C * ((Icc (-h) h)ᶜ).indicator K.time u := by
    by_cases hu : u ∈ Icc (-h) h
    · rw [indicator_of_notMem (show u ∉ (Icc (-h) h)ᶜ from not_not.mpr hu), mul_zero, add_zero]
      simpa only [mul_comm D] using mul_le_mul_of_nonneg_left (hlocal hu) (K.nonneg u)
    · rw [indicator_of_mem (show u ∈ (Icc (-h) h)ᶜ from hu)]
      have Hd : a (x - h + u) - a x ≤ C := by linarith [hC (x - h + u), h0 x]
      have := mul_le_mul_of_nonneg_left Hd (K.nonneg u)
      nlinarith [mul_nonneg hD (K.nonneg u)]
  have hi := integrable_average_integrand ha h0 hC K (x - h)
  have ht := K.time_integrable.indicator (s := (Icc (-h) h)ᶜ) measurableSet_Icc.compl
  have hl : Integrable (fun u ↦ K.time u * (a (x - h + u) - a x)) := by
    simp_rw [mul_sub]
    exact hi.sub (K.time_integrable.mul_const (a x))
  have H := integral_mono hl ((K.time_integrable.const_mul D).add (ht.const_mul C)) hp
  simp_rw [Pi.add_apply, mul_sub] at H
  rw [integral_sub hi (K.time_integrable.mul_const (a x)), integral_mul_const,
    K.mass_one, one_mul, integral_add (K.time_integrable.const_mul D) (ht.const_mul C),
    integral_const_mul, integral_const_mul, integral_indicator measurableSet_Icc.compl,
    K.mass_one, mul_one] at H
  exact H

/-- A bounded nonnegative slowly decreasing function is recovered from the limits
of its positive band-limited averages. -/
theorem tendsto_one_of_averages {a : ℝ → ℝ} {C : ℝ} (hCpos : 0 < C)
    (ha : Measurable a) (h0 : ∀ t, 0 ≤ a t) (hC : ∀ t, a t ≤ C)
    (hs : ∀ x y : ℝ, x ≤ y → a x ≤ Real.exp (y - x) * a y)
    (hav : ∀ K : BandlimitedKernel, Tendsto (average K a) atTop (𝓝 1)) :
    Tendsto a atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have HD : Tendsto (fun h : ℝ ↦ C * (Real.exp (2 * h) - 1)) (𝓝[>] 0) (𝓝 0) := by
    have H : Continuous (fun h : ℝ ↦ C * (Real.exp (2 * h) - 1)) := by fun_prop
    simpa using (H.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h, hh, hD⟩ := (hpos.and (HD.eventually (gt_mem_nhds hε3))).exists
  obtain ⟨K, hK⟩ := exists_concentrated_bandlimitedKernel (show 0 < h from hh)
    (show 0 < ε / 3 / C by positivity)
  have htail : C * (∫ u in (Icc (-h) h)ᶜ, K.time u) < ε / 3 := by
    simpa only [mul_comm] using (lt_div_iff₀ hCpos).mp hK
  have Hplus : Tendsto (fun x : ℝ ↦ average K a (x + h)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, id_eq] using
      (hav K).comp (tendsto_atTop_add_const_right atTop h tendsto_id)
  have Hminus : Tendsto (fun x : ℝ ↦ average K a (x - h)) atTop (𝓝 1) := by
    simpa only [sub_eq_add_neg, Function.comp_def, id_eq] using
      (hav K).comp (tendsto_atTop_add_const_right atTop (-h) tendsto_id)
  filter_upwards [(Hplus.eventually (gt_mem_nhds (show 1 < 1 + ε / 3 by linarith))),
    (Hminus.eventually (lt_mem_nhds (show 1 - ε / 3 < 1 by linarith)))] with x hplus hminus
  have hu := le_forward_average ha h0 hC hs K hh x
  have hl := backward_average_le ha h0 hC hs K hh x
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith

/-- Translating an `L¹` function into the positive half-line recovers its full mass. -/
lemma tendsto_halfLine_mass {k : ℝ → ℝ} (hk : Integrable k) :
    Tendsto (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), k (t - x)) atTop (𝓝 (∫ t, k t)) := by
  classical
  have heq (x : ℝ) : (∫ t in Ioi (0 : ℝ), k (t - x)) =
      ∫ u, {u : ℝ | 0 < x + u}.indicator k u := by
    rw [← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self ((Ioi (0 : ℝ)).indicator (fun t ↦ k (t - x))) x]
    apply integral_congr_ae
    filter_upwards with u
    simp only [indicator_apply, mem_Ioi, mem_ofPred_eq, add_sub_cancel_left]
  simp_rw [heq]
  apply tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖k u‖)
  · filter_upwards with x
    exact hk.aestronglyMeasurable.indicator (by measurability)
  · filter_upwards with x
    filter_upwards with u
    by_cases hu : 0 < x + u <;> simp [hu]
  · exact hk.norm
  · filter_upwards with u
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (-u)] with x hx
    have hu : 0 < x + u := by linarith
    simp [hu]

lemma smoothing_eq_average_sub {a : ℝ → ℝ} {C : ℝ}
    (ha : Measurable a) (h0 : ∀ t, 0 ≤ a t) (hC : ∀ t, a t ≤ C)
    (hv : ∀ t, t ≤ 0 → a t = 0) (K : BandlimitedKernel) (x : ℝ) :
    (∫ t in Ioi (0 : ℝ), ((a t : ℂ) - 1) * 𝓕 K.frequency (t - x)) =
      ((average K a x - ∫ t in Ioi (0 : ℝ), K.time (t - x) : ℝ) : ℂ) := by
  have hk := K.time_integrable.comp_sub_right x
  have haK : Integrable (fun t ↦ a t * K.time (t - x)) :=
    hk.bdd_mul ha.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by simpa only [Real.norm_of_nonneg (h0 t)] using hC t)
  calc
    _ = ((∫ t in Ioi (0 : ℝ), (a t - 1) * K.time (t - x) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with t
      rw [K.fourier_eq]
      push_cast
      rfl
    _ = _ := by
      congr 1
      simp_rw [sub_mul, one_mul]
      rw [integral_sub haK.integrableOn hk.integrableOn]
      congr 1
      rw [average_eq_integral]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [hv t (not_lt.mp ht), zero_mul]

/-- The continuous Laplace boundary yields the required mass-one averages.
This bridges the one-sided Fourier theorem to the real unsmoothing inequalities. -/
lemma tendsto_average_one_of_laplace_boundary {a : ℝ → ℝ} {C : ℝ} {F : ℂ → ℂ}
    (ha : Measurable a) (h0 : ∀ t, 0 ≤ a t) (hC : ∀ t, a t ≤ C)
    (hv : ∀ t, t ≤ 0 → a t = 0)
    (hF : ContinuousOn F {z | 0 ≤ z.re})
    (hLap : ∀ z : ℂ, 0 < z.re → laplace (fun t ↦ (a t : ℂ) - 1) z = F z)
    (K : BandlimitedKernel) : Tendsto (average K a) atTop (𝓝 1) := by
  have hb : AEStronglyMeasurable (fun t ↦ (a t : ℂ) - 1) :=
    ((Complex.measurable_ofReal.comp ha).sub measurable_const).aestronglyMeasurable
  have hB (t : ℝ) : ‖(a t : ℂ) - 1‖ ≤ C + 1 := by
    calc
      ‖(a t : ℂ) - 1‖ ≤ ‖(a t : ℂ)‖ + 1 := by simpa using norm_sub_le (a t : ℂ) 1
      _ ≤ C + 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (h0 t)]
        linarith [hC t]
  have H := tendsto_smoothing_zero hb hB hF hLap
    K.frequency_integrable K.frequency_compact K.fourier_integrable
  simp_rw [smoothing_eq_average_sub ha h0 hC hv K] at H
  have Hr : Tendsto (fun x : ℝ ↦ average K a x - ∫ t in Ioi (0 : ℝ), K.time (t - x))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
      (Complex.continuous_re.tendsto (0 : ℂ)).comp H
  simpa only [sub_add_cancel, K.mass_one, zero_add] using Hr.add (tendsto_halfLine_mass K.time_integrable)

/-- **Bounded Tauberian theorem.** A bounded nonnegative, exponentially slowly
decreasing function supported on the positive half-line tends to one when the
Laplace transform of its remainder has a continuous boundary on `Re z = 0`.
All smoothing and unsmoothing steps are proved in the imported/new modules. -/
theorem tendsto_one_of_laplace_boundary {a : ℝ → ℝ} {C : ℝ} {F : ℂ → ℂ}
    (hCpos : 0 < C) (ha : Measurable a) (h0 : ∀ t, 0 ≤ a t) (hC : ∀ t, a t ≤ C)
    (hv : ∀ t, t ≤ 0 → a t = 0)
    (hs : ∀ x y : ℝ, x ≤ y → a x ≤ Real.exp (y - x) * a y)
    (hF : ContinuousOn F {z | 0 ≤ z.re})
    (hLap : ∀ z : ℂ, 0 < z.re → laplace (fun t ↦ (a t : ℂ) - 1) z = F z) :
    Tendsto a atTop (𝓝 1) :=
  tendsto_one_of_averages hCpos ha h0 hC hs
    (tendsto_average_one_of_laplace_boundary ha h0 hC hv hF hLap)

end Tauberian

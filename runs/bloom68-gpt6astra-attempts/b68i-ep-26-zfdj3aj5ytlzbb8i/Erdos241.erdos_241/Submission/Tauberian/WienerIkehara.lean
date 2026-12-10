import Submission.Tauberian.Unsmoothing

/-!
# Bounded Wiener--Ikehara

Nonnegative coefficients with a linearly bounded summatory function and a
continuous boundary remainder at the pole of residue one satisfy `A(x)/x → 1`.

The Fourier smoothing, construction of positive bandlimited kernels, and
monotone-summatory unsmoothing are all proved in the imported `Submission` files.
-/

noncomputable section

namespace Erdos241.Tauberian

open Filter Finset MeasureTheory
open scoped Topology FourierTransform

/-- The positive half-line's indicator, used for the main term. -/
def positiveStep : ℝ → ℝ := (Set.Ioi 0).indicator (fun _ ↦ 1)

lemma positiveStep_measurable : Measurable positiveStep :=
  measurable_const.indicator measurableSet_Ioi

lemma positiveStep_nonneg (t : ℝ) : 0 ≤ positiveStep t := by
  by_cases ht : 0 < t <;> simp [positiveStep, ht]

lemma positiveStep_le_one (t : ℝ) : positiveStep t ≤ 1 := by
  by_cases ht : 0 < t <;> simp [positiveStep, ht]

lemma positiveStep_kernelMean_tendsto (K : BandlimitedKernel) :
    Tendsto (kernelMean positiveStep K) atTop (𝓝 1) := by
  rw [← K.integral_eq_one]
  apply tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ ‖K u‖)
  · filter_upwards [] with T
    exact (kernelMean_integrable positiveStep_measurable positiveStep_nonneg
      positiveStep_le_one K T).aestronglyMeasurable
  · filter_upwards [] with T
    filter_upwards [] with u
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (positiveStep_nonneg _)]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (positiveStep_le_one (T + u)) (norm_nonneg (K u))
  · exact K.integrable.norm
  · filter_upwards [] with u
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (-u)] with T hT
    simp [positiveStep, show 0 < T + u by linarith]

/-- The only exceptional point in the half-line decomposition is zero. -/
lemma logRemainder_eq_sub_step (a : ℕ → ℝ) {t : ℝ} (ht : t ≠ 0) :
    logRemainder a t = (logSummatory a t : ℂ) - (positiveStep t : ℂ) := by
  by_cases htpos : 0 < t
  · simp [logRemainder, positiveStep, htpos]
  · have htneg : t < 0 := lt_of_le_of_ne (not_lt.mp htpos) ht
    simp [logRemainder, positiveStep, htpos, logSummatory_eq_zero_of_neg a htneg]

lemma logRemainder_kernel_identity {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → summatory a x ≤ C * x) (K : BandlimitedKernel) (T : ℝ) :
    (∫ t : ℝ, logRemainder a t * 𝓕 K.frequencyTest (t - T)) =
      ((kernelMean (logSummatory a) K T - kernelMean positiveStep K T : ℝ) : ℂ) := by
  calc
    (∫ t : ℝ, logRemainder a t * 𝓕 K.frequencyTest (t - T)) =
        ∫ u : ℝ, logRemainder a (T + u) * 𝓕 K.frequencyTest ((T + u) - T) :=
      (integral_add_left_eq_self _ T).symm
    _ = ∫ u : ℝ, ((logSummatory a (T + u) * K u - positiveStep (T + u) * K u : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (-T)] with u hu
      rw [logRemainder_eq_sub_step a (by intro h; apply hu; linarith),
        add_sub_cancel_left, K.fourier_eq]
      push_cast
      ring
    _ = ((kernelMean (logSummatory a) K T - kernelMean positiveStep K T : ℝ) : ℂ) := by
      rw [integral_complex_ofReal, integral_sub
        (kernelMean_integrable (logSummatory_measurable ha) (logSummatory_nonneg ha)
          (logSummatory_le hC) K T)
        (kernelMean_integrable positiveStep_measurable positiveStep_nonneg positiveStep_le_one K T)]
      rfl

/-- Every constructed probability-kernel average of the logarithmic sum tends to one. -/
theorem logSummatory_kernelMean_tendsto {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → summatory a x ≤ C * x) {G : ℂ → ℂ}
    (hGc : ContinuousOn G {s | 1 ≤ s.re})
    (hG : ∀ s : ℂ, 1 < s.re →
      G s = LSeries (fun n ↦ (a n : ℂ)) s - 1 / (s - 1)) (K : BandlimitedKernel) :
    Tendsto (kernelMean (logSummatory a) K) atTop (𝓝 1) := by
  have hkF : Integrable (𝓕 K.frequencyTest) := by
    have hi := Complex.ofRealCLM.integrable_comp K.integrable
    exact hi.congr (Filter.Eventually.of_forall fun t ↦ (K.fourier_eq t).symm)
  have h := summatory_boundary_fourier_tendsto ha hC hGc hG
    K.continuous_frequencyTest K.hasCompactSupport_frequencyTest hkF
  have hdiff : Tendsto
      (fun T : ℝ ↦ kernelMean (logSummatory a) K T - kernelMean positiveStep K T)
      atTop (𝓝 0) := by
    have hr := (Complex.continuous_re.tendsto 0).comp h
    simpa only [Function.comp_def, logRemainder_kernel_identity ha hC K,
      Complex.ofReal_re, Complex.zero_re] using hr
  simpa only [sub_add_cancel, zero_add] using hdiff.add (positiveStep_kernelMean_tendsto K)

/-- The logarithmic-scale conclusion of bounded Wiener--Ikehara. -/
theorem logSummatory_tendsto {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → summatory a x ≤ C * x) {G : ℂ → ℂ}
    (hGc : ContinuousOn G {s | 1 ≤ s.re})
    (hG : ∀ s : ℂ, 1 < s.re →
      G s = LSeries (fun n ↦ (a n : ℂ)) s - 1 / (s - 1)) :
    Tendsto (logSummatory a) atTop (𝓝 1) :=
  tendsto_of_kernelMeans (logSummatory_measurable ha) (logSummatory_nonneg ha)
    (logSummatory_le hC) (fun t _ hh ↦ logSummatory_slow_decrease ha t hh)
    (logSummatory_kernelMean_tendsto ha hC hGc hG)

/-- **Bounded Wiener--Ikehara**, in the precise coefficient-sum form required
for the Bose--Chowla lower asymptotic. -/
theorem bounded_wiener_ikehara (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hbound : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → (∑ n ∈ Ioc 0 ⌊x⌋₊, a n) ≤ C * x)
    (hboundary : ∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        G s = LSeries (fun n ↦ (a n : ℂ)) s - 1 / (s - 1)) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊, a n) / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨G, hGc, hG⟩ := hboundary
  have h := (logSummatory_tendsto ha hC hGc hG).comp Real.tendsto_log_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, logSummatory, Real.exp_log hx, summatory]

/-- The literal proposition from the supplied research interface, repeated here
so the resulting proof is self-contained under `Submission/`. -/
def BoundedWienerIkehara : Prop :=
  ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
    (∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → (∑ n ∈ Ioc 0 ⌊x⌋₊, a n) ≤ C * x) →
    (∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        G s = LSeries (fun n ↦ (a n : ℂ)) s - 1 / (s - 1)) →
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊, a n) / x) atTop (𝓝 1)

/-- The missing proposition is now proved, not assumed. -/
theorem boundedWienerIkehara : BoundedWienerIkehara := bounded_wiener_ikehara

end Erdos241.Tauberian

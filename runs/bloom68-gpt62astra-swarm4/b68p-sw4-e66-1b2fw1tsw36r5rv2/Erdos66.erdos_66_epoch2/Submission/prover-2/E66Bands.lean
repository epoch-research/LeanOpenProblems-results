import Submission.E66Certificate

/-! Dyadic transfer, the finite union bound on each band, and first Borel–Cantelli. -/
noncomputable section
open Filter MeasureTheory Real Finset
open scoped Topology ENNReal
namespace E66Certificate

/-- Uniform eventual statements over the powers-of-two bands are equivalent to eventual
statements over all natural targets. -/
theorem eventually_bands_iff {Q : ℕ → Prop} :
    (∀ᶠ t : ℕ in atTop, ∀ n ∈ band t, Q n) ↔ ∀ᶠ n in atTop, Q n := by
  constructor
  · rintro H
    obtain ⟨T, hT⟩ := eventually_atTop.1 H
    filter_upwards [eventually_ge_atTop (2^T)] with n hn
    have hpos : 0 < n := lt_of_lt_of_le (pow_pos (by norm_num) _) hn
    exact hT (Nat.log 2 n) (Nat.le_log_of_pow_le (by decide) hn) n
      (mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hpos.ne', Nat.lt_pow_succ_log_self (by decide) n⟩)
  · rintro H
    obtain ⟨N, hN⟩ := eventually_atTop.1 H
    filter_upwards [eventually_ge_atTop N] with t ht
    exact fun _ hn ↦ hN _ (ht.trans (t.lt_two_pow_self.le.trans (mem_Ico.mp hn).1))

lemma band_log_le {t n : ℕ} (hn : n ∈ band t) : (t:ℝ) * log 2 ≤ log n := by
  have hn' : (2:ℝ)^t ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
  simpa only [log_pow] using log_le_log (by positivity : 0 < (2:ℝ)^t) hn'

lemma band_card_le_exp (t : ℕ) : ((band t).card : ℝ) ≤ exp (1 * t) := by
  have hc : (band t).card = 2^t := by simp [band, pow_succ, Nat.mul_two]
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  rw [hc, Nat.cast_pow, Nat.cast_ofNat]
  calc
    (2:ℝ)^t ≤ (exp 1)^t := pow_le_pow_left₀ (by norm_num) he _
    _ = _ := by rw [← exp_nat_mul, mul_one, one_mul]

/-- An exponential tail per event pays for an exponential number of events per band when its
rate is strictly larger than the counting rate. Independence across bands is *not* needed. -/
theorem ae_avoid_unions {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (I : ℕ → Finset ι) (E : ℕ → ι → Set Ω) {A B C : ℝ} (hAB : B < A) (hC : 0 ≤ C)
    (hI : ∀ᶠ t in atTop, ((I t).card : ℝ) ≤ exp (B*t))
    (hE : ∀ᶠ t in atTop, ∀ i ∈ I t, μ.real (E t i) ≤ C * exp (-A*t)) :
    ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, ∀ i ∈ I t, ω ∉ E t i := by
  let U (t : ℕ) := ⋃ i ∈ I t, E t i
  have hU : ∀ᶠ t in atTop, μ.real (U t) ≤ C * exp (t*(B-A)) := by
    filter_upwards [hI, hE] with t hcnt htail
    calc
      _ ≤ ∑ i ∈ I t, μ.real (E t i) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ I t, C * exp (-A*t) := sum_le_sum htail
      _ = ((I t).card:ℝ) * (C * exp (-A*t)) := by simp
      _ ≤ exp (B*t) * (C * exp (-A*t)) := by gcongr
      _ = C * exp (t*(B-A)) := by rw [mul_left_comm, ← exp_add]; congr 2; ring
  have hs : Summable (fun t ↦ μ.real (U t)) := by
    apply ((summable_exp_nat_mul_iff.mpr (sub_neg.mpr hAB)).mul_left C).of_norm_bounded_eventually_nat
    simpa only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using hU
  have hf : (∑' t, μ (U t)) ≠ ⊤ := by
    have heq := ENNReal.ofReal_tsum_of_nonneg (fun t ↦ measureReal_nonneg (μ := μ) (s := U t)) hs
    have heq' : (∑' t, ENNReal.ofReal (μ.real (U t))) = ∑' t, μ (U t) :=
      tsum_congr fun t ↦ ofReal_measureReal (measure_ne_top μ (U t))
    rw [← heq', ← heq]; exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hf] with ω hω
  exact hω.mono fun t ht i hi hx ↦ ht (Set.mem_iUnion₂.mpr ⟨i, hi, hx⟩)

/-- Combine countably many almost-sure accuracy requirements without requiring the exceptional
sets for different accuracies to be identical. -/
theorem ae_tendsto_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℕ → ℝ} {a : ℝ}
    (h : ∀ ε > 0, ε ≤ 1 → ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |f ω n - a| < ε) :
    ∀ᵐ ω ∂μ, Tendsto (f ω) atTop (𝓝 a) := by
  have H (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |f ω n - a| < 1 / ((k:ℝ)+1) :=
    h _ (by positivity) ((div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  filter_upwards [ae_all_iff.2 H] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (hω k).mono fun n hn ↦ by rw [Real.dist_eq]; exact hn.trans hk

end E66Certificate

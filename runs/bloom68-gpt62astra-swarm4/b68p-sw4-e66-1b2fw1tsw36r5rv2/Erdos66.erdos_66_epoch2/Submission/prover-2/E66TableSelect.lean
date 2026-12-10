import Submission.E66Thin

/-! Selection of the random macro tables before final thinning. No independence of shifts across
different values of the target `n` is required. -/
noncomputable section
open MeasureTheory Filter Real Finset
open scoped Topology
namespace E66Certificate

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma ae_eventually_of_band_tail (F : ℕ → ℕ → Set Ω)
    (hF : ∀ᶠ t : ℕ in atTop, ∀ n ∈ band t, μ.real (F t n) ≤ exp (-(2:ℝ)*t)) :
    ∀ᵐ ω ∂μ, ∀ᶠ t : ℕ in atTop, ∀ n ∈ band t, ω ∉ F t n :=
  ae_avoid_unions μ band F (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) ≤ 1)
    (Eventually.of_forall band_card_le_exp) (by simpa only [one_mul] using hF)

lemma ae_normalized_diff (Y : Ω → ℕ → ℝ) (y : ℕ → ℝ)
    (hY : ∀ ε > (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ n ∈ band t,
      μ.real {ω | ε*t ≤ |Y ω n - y n|} ≤ exp (-(2:ℝ)*t)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (Y ω n - y n)/log n) atTop (𝓝 0) := by
  apply ae_tendsto_real
  intro ε hε _
  let η := ε * log 2
  have hη : 0 < η := mul_pos hε (log_pos (by norm_num))
  have h := ae_eventually_of_band_tail μ (fun t n ↦ {ω | η*(t:ℝ) ≤ |Y ω n-y n|}) (hY η hη)
  filter_upwards [h] with ω hω
  have hh : ∀ᶠ n : ℕ in atTop, |Y ω n - y n| < ε * log n := by
    apply eventually_bands_iff.mp
    filter_upwards [hω] with t ht
    intro n hn
    have hh : |Y ω n - y n| < η*t := lt_of_not_ge (ht n hn)
    apply hh.trans_le
    simpa only [η, mul_left_comm, mul_assoc, mul_comm] using
      mul_le_mul_of_nonneg_left (band_log_le hn) hε.le
  filter_upwards [hh, eventually_log_nat_pos] with n hn hlog
  simpa only [sub_zero, abs_div, abs_of_pos hlog] using (div_lt_iff₀ hlog).mpr hn

/-- Marginal tail estimates with any deterministic degree and sparse-mean requirement K let us
pay simultaneously for every K using countability and monotonicity. -/
lemma ae_mass_tiny (D : ℕ → ℕ) (Y : Ω → ℕ → ℝ)
    (hY : ∀ K : ℕ, ∀ᶠ t : ℕ in atTop, ∀ n ∈ band t,
      μ.real {ω | (t:ℝ)*exp (-(K:ℝ)*D t) < Y ω n} ≤ exp (-(2:ℝ)*t)) :
    ∀ᵐ ω ∂μ, ∀ K > (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ n ∈ band t,
      Y ω n ≤ (t:ℝ)*exp (-K*D t) := by
  have h : ∀ K : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ t : ℕ in atTop, ∀ n ∈ band t,
      Y ω n ≤ (t:ℝ)*exp (-(K:ℝ)*D t) := by
    intro K
    simpa only [Set.mem_ofPred_eq, not_lt] using
      ae_eventually_of_band_tail μ (fun t n ↦ {ω | (t:ℝ)*exp (-(K:ℝ)*D t) < Y ω n}) (hY K)
  filter_upwards [ae_all_iff.2 h] with ω hω
  intro K _
  obtain ⟨l,hl⟩ := exists_nat_ge K
  filter_upwards [hω l] with t ht
  intro n hn
  exact (ht n hn).trans (by gcongr)

end
end E66Certificate
namespace E66Certificate
open MeasureTheory Filter Real Finset
section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (H : Ω → Host) (P : (ω : Ω) → Parts (H ω))

/-- Shift-table stage: estimates on the means (no final Bernoulli sampling yet). The template
constructor should supply the deterministic good-profile bound and degree bounds pointwise. -/
structure Marginal (y : ℕ → ℝ) (c : ℝ) where
  target : Tendsto (fun n : ℕ ↦ y n / log n) atTop (𝓝 c)
  goodTail : ∀ ε > (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ n ∈ band t,
    μ.real {ω | ε*t ≤ |(H ω).mass n ((P ω).good n) - y n|} ≤ exp (-(2:ℝ)*t)
  rareTail : ∀ ε > (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ n ∈ band t,
    μ.real {ω | ε*t ≤ (((P ω).rare n).card : ℝ)} ≤ exp (-(2:ℝ)*t)
  entropy : ∀ ω, ∀ δ > (0:ℝ), ∀ᶠ t : ℕ in atTop,
    ((profiles (H ω) (P ω) t).card : ℝ) ≤ exp (δ*t)
  D : Fin 2 → ℕ → ℕ
  D_pos : ∀ i t, 0 < D i t
  D_small : ∀ i, ∀ᶠ t : ℕ in atTop, D i t ≤ t
  degree : ∀ ω i, ∀ᶠ t : ℕ in atTop, ∀ n ∈ band t, ∀ a ∈ (P ω).bad i n,
    overlap (H ω) n ((P ω).bad i n) a ≤ D i t
  badTail : ∀ i : Fin 2, ∀ K : ℕ, ∀ᶠ t : ℕ in atTop, ∀ n ∈ band t,
    μ.real {ω | (t:ℝ)*exp (-(K:ℝ)*D i t) < (H ω).mass n ((P ω).bad i n)}
      ≤ exp (-(2:ℝ)*t)

lemma Marginal.exists_bounds {y : ℕ → ℝ} {c : ℝ} (hm : Marginal μ H P y c) :
    ∃ ω, Nonempty (Bounds (H ω) (P ω) c) := by
  have hgood := ae_normalized_diff μ (fun ω n ↦ (H ω).mass n ((P ω).good n)) y hm.goodTail
  have hrare := ae_normalized_diff μ (fun ω n ↦ (((P ω).rare n).card : ℝ)) 0
    (by simpa only [Pi.zero_apply, sub_zero, Nat.abs_cast] using hm.rareTail)
  have hbad (i : Fin 2) := ae_mass_tiny μ (hm.D i) (fun ω n ↦ (H ω).mass n ((P ω).bad i n)) (hm.badTail i)
  obtain ⟨ω, hw⟩ := ((hgood.and hrare).and (ae_all_iff.2 hbad)).exists
  refine ⟨ω, ⟨?_⟩⟩
  refine ⟨?_, ?_, hm.entropy ω,hm.D, hm.D_pos, hm.D_small, hm.degree ω, hw.2⟩
  · have hx := hw.1.1.add hm.target
    simpa [sub_div] using hx
  · simpa using hw.1.2

end
end E66Certificate

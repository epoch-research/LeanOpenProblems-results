import Submission.E101.Stationary.KeepBasic

/-!
# Finite crop inputs to the keep extension

A source may be specified by the finite set it selected in the old lab. A
lower bound on the probability of passing a fixed density threshold implies
a lower bound on the *unconditional* mean, even if all failing samples are
empty. None of these identities need stationarity or ergodicity.
-/

namespace E101.Stationary.Keep

open E101.Process MeasureTheory Finset Filter
open scoped Topology

/-- Bits of a finite selection, zero elsewhere. -/
def ofFinset (T : Finset Cell) : Bits := fun p => decide (p ∈ T)

@[simp] theorem ofFinset_apply {T : Finset Cell} {p : Cell} : ofFinset T p = true ↔ p ∈ T := by simp [ofFinset]

theorem count_ofFinset (W T : Finset Cell) : count W (ofFinset T) = (W ∩ T).card := by
  simp [count, ofFinset, filter_mem_eq_inter]

/-- In the usual single-crop experiment each selected cell has exactly one scoring translate. -/
theorem sum_score_ofFinset {W T : Finset Cell} (h : T ⊆ W) :
    (∑ g ∈ W, score (shift g (ofFinset T))) = (T.card : ℝ) := by
  rw [sum_score_shift, count_ofFinset, inter_eq_right.mpr h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {k live : Ω → Bits}

/-- Only coordinatewise measurability of the finite choices is needed. -/
theorem measurable_ofFinset {T : Ω → Finset Cell} (h : ∀ p, MeasurableSet {ω | p ∈ T ω}) :
    Measurable (fun ω => ofFinset (T ω)) := by
  refine measurable_pi_lambda _ fun p => ?_
  exact Measurable.ite (h p) measurable_const measurable_const

omit [IsFiniteMeasure μ] in
/-- Integral-of-density and expected-count/area forms of the lower bound are interchangeable. -/
theorem integral_density_eq_count_div (W : Finset Cell) :
    (∫ ω, density W (k ω) ∂μ) = (∫ ω, (count W (k ω) : ℝ) ∂μ) / W.card :=
  integral_div ..

/-- The same expected density as an average of the one-site retention probabilities. -/
theorem integral_density_eq_avg_prob (W : Finset Cell) (hk : Measurable k) :
    (∫ ω, density W (k ω) ∂μ) = (∑ g ∈ W, μ.real {ω | k ω g = true}) / W.card := by
  rw [integral_density_eq_count_div]; simp_rw [← sum_score_shift]
  rw [integral_finsetSum (f := fun g ω => score (shift g (k ω))) W
    (fun g _ => integrable_score ((continuous_shift g).measurable.comp hk))]
  congr 1; apply sum_congr rfl; intro g _
  simpa only [shift_apply, add_zero] using integral_score_eq_real (μ := μ)
    (k := fun ω => shift g (k ω)) ((continuous_shift g).measurable.comp hk)

/-- A finite source with probability at least `p` of keeping a fraction `d` has expected
fraction at least `p*d`. There is no independence or stationary-source hypothesis. -/
theorem le_integral_density_of_prob (W : Finset Cell) (hk : Measurable k) {p d : ℝ} (hd : 0 ≤ d)
    (hp : p ≤ μ.real {ω | d ≤ density W (k ω)}) : p*d ≤ ∫ ω, density W (k ω) ∂μ := by
  let A := {ω | d ≤ density W (k ω)}
  have hm : MeasurableSet A := measurableSet_le measurable_const ((continuous_density W).measurable.comp hk)
  calc
    p*d ≤ μ.real A * d := mul_le_mul_of_nonneg_right hp hd
    _ = ∫ ω, A.indicator (fun _ => d) ω ∂μ := (integral_indicator_const d hm).symm
    _ ≤ _ := integral_mono ((integrable_const _).indicator hm) (integrable_density hk W) fun ω => by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]; exact hω
      · simpa only [Set.indicator_of_notMem hω] using density_nonneg W (k ω)

variable [AddAction Cell Ω] {W : ℕ → Finset Cell} {u : ℕ → Ω → Bits}

omit [IsFiniteMeasure μ] in
/-- Exact a.e. re-rooted implications are a special case of defect tending to zero. -/
theorem tendsto_defect_of_ae (P : List Cell) {A : Set Ω}
    (h : ∀ n, ∀ g ∈ W n, ∀ᵐ ω ∂μ, (∀ p ∈ P, u n ω (g + p) = true) → g +ᵥ ω ∈ A) :
    Tendsto (fun n => defect μ (W n) (u n) P A) atTop (𝓝 0) := by
  simp only [fun n => defect_eq_zero (W n) P (h n), tendsto_const_nhds]

omit [IsFiniteMeasure μ] in
/-- To keep only live bits, it suffices to check containment in the *old* lab and a.e.
covariance of the live record. The source choices themselves need not be covariant. -/
theorem tendsto_live_defect (he : ∀ g : Cell, ∀ᵐ ω ∂μ, live (g +ᵥ ω) = shift g (live ω))
    (hsub : ∀ n, ∀ᵐ ω ∂μ, ∀ p, u n ω p = true → live ω p = true) (p : Cell) :
    Tendsto (fun n => defect μ (W n) (u n) [p] {ω | live ω p = true}) atTop (𝓝 0) := by
  apply tendsto_defect_of_ae; intro n g _
  filter_upwards [he g, hsub n] with ω heω hsubω
  intro h; exact (congrFun heω p).trans (hsubω _ (h p (by simp)))

end E101.Stationary.Keep

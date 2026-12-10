import Mathlib

/-! # Rounding measurable random fractional proper colorings -/

open MeasureTheory Filter Set

namespace HN

private noncomputable def firstPositive8 (v : Fin 5 → ℝ) : Fin 5 :=
  if 0 < v 0 then 0 else if 0 < v 1 then 1 else if 0 < v 2 then 2
  else if 0 < v 3 then 3 else 4

private theorem firstPositive8_pos (v : Fin 5 → ℝ) (h : ∃ i, 0 < v i) :
    0 < v (firstPositive8 v) := by
  unfold firstPositive8
  repeat' split_ifs with h0 h1 h2 h3
  all_goals first | assumption | obtain ⟨i,hi⟩ := h; fin_cases i <;> simp_all <;> linarith

private theorem firstPositive8_measurable {S : Type*} [MeasurableSpace S]
    {f : Fin 5 → S → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable fun x => firstPositive8 (fun i => f i x) := by
  dsimp [firstPositive8]
  repeat' first | apply Measurable.ite (measurableSet_lt measurable_const (hf _)) measurable_const | exact measurable_const

/-- If, at each parameter, one of the jointly measurable weights almost surely is
positive, and all those supports are a.s. disjoint across prescribed countably
many shifts, a single measurable sample of choices works for Lebesgue almost
every spatial parameter for *each* shift. -/
theorem sample_of_random_weights {Ω D : Type*} [MeasurableSpace Ω] [Countable D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : D → ℂ)
    (F : Fin 5 → ℂ × Ω → ℝ) (hF : ∀ i, Measurable (F i))
    (hcov : ∀ z, ∀ᵐ ω ∂μ, ∃ i, 0 < F i (z,ω))
    (hedge : ∀ d z i, ∀ᵐ ω ∂μ, F i (z,ω) * F i (z+u d,ω) = 0) :
    ∃ c : ℂ → Fin 5, Measurable c ∧ ∀ d, ∀ᵐ z ∂volume, c z ≠ c (z+u d) := by
  let g (p : ℂ × Ω) := firstPositive8 fun i => F i p
  have hg : Measurable g := firstPositive8_measurable hF
  have H (d : D) (z : ℂ) : ∀ᵐ ω ∂μ, g (z,ω) ≠ g (z+u d,ω) := by
    filter_upwards [hcov z, hcov (z+u d), ae_all_iff.2 (hedge d z)] with ω hz hz' hprod
    have h1 : 0 < F (g (z,ω)) (z,ω) := firstPositive8_pos _ hz
    have h2 : 0 < F (g (z+u d,ω)) (z+u d,ω) := firstPositive8_pos _ hz'
    intro he
    rw [←he] at h2
    exact (mul_pos h1 h2).ne' (hprod _)
  have K (d : D) : ∀ᵐ ω ∂μ, ∀ᵐ z ∂volume, g (z,ω) ≠ g (z+u d,ω) := by
    apply (Measure.ae_ae_comm ?_).1 (ae_of_all _ (H d))
    exact (measurableSet_eq_fun hg (hg.comp ((measurable_fst.add_const _).prodMk measurable_snd))).compl
  obtain ⟨ω,hω⟩ := (ae_all_iff.2 K).exists
  exact ⟨fun z => g (z,ω), hg.comp (measurable_id.prodMk measurable_const), hω⟩

/-- Orthogonality of two positive `L²(μ)` elements is a pointwise a.e. disjointness statement. -/
theorem ae_mul_eq_zero_of_inner_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Lp ℝ 2 μ} (hf : ∀ᵐ ω ∂μ, 0 ≤ f ω) (hg : ∀ᵐ ω ∂μ, 0 ≤ g ω)
    (hfg : inner ℝ f g = 0) : ∀ᵐ ω ∂μ, f ω * g ω = 0 := by
  have hn : ∀ᵐ ω ∂μ, 0 ≤ f ω * g ω := by filter_upwards [hf,hg] with ω hf hg using mul_nonneg hf hg
  have hi : Integrable (fun ω => f ω * g ω) μ := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) f g
  have h : ∫ ω, f ω * g ω ∂μ = 0 := by simpa only [L2.inner_def,Real.inner_apply] using hfg
  exact (integral_eq_zero_iff_of_nonneg_ae hn hi).1 h

end HN

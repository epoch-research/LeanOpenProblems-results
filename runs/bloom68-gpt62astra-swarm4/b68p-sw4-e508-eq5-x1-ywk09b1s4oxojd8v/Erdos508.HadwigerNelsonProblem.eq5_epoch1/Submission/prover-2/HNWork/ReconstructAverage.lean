import Submission.HNWork.MicroSites

/-! # The physical part of a finite one-site spectrum

The averaging windows are common to all observables: at stage `n` use the
reciprocals of `n+1,...,2n+1`. Haar orthogonality gives squared norm `1/(n+1)`.
A single subsequence therefore separates Haar from every physical character.
-/
noncomputable section
open Set Filter Function MeasureTheory Topology
open scoped ENNReal ComplexConjugate InnerProductSpace BigOperators
namespace HNWork.Reconstruct
open HNWork.Stationary HNWork.Dual HNWork.Micro

/-- The only spectral classification property used below. -/
def Split (ν : Measure (X Ω)) : Prop := ∃ c : ℝ≥0∞, ∃ ρ : Measure (X Ω),
  ν = c • haar Ω + ρ ∧ ∀ᵐ χ ∂ρ, Continuous χ.val

/-- Full classification hypothesis, if available. The stationary version only
requires `Split` on the particular color-indicator spectra. -/
def SpectralClassification : Prop := ∀ ν : FiniteMeasure (X Ω),
  (∀ u : U, MeasurePreserving (dualRotate u) (ν : Measure _) ν) → Split ν

def tiny (j : ℕ) : Ω := ((j : Ω) + 1)⁻¹

theorem tiny_injective : Injective tiny := by
  intro i j h
  simpa [tiny] using h

theorem tiny_tendsto : Tendsto tiny atTop (𝓝 0) := by
  unfold tiny
  simpa only [Function.comp_def, Nat.cast_add_one] using
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := Ω)).comp (tendsto_add_atTop_nat 1)

private def window (n : ℕ) := Finset.range (n+1)
private lemma window_nonempty (n : ℕ) : (window n).Nonempty := ⟨0, by simp [window]⟩

/-- Shift all the sites of the window by `a`. -/
def windowPoly (a : Ω) (n : ℕ) : C(X Ω, ℂ) :=
  𝔼 j ∈ window n, e (a + tiny (n+j))

theorem windowPoly_apply (a : Ω) (n : ℕ) (χ : X Ω) : windowPoly a n χ =
    𝔼 j ∈ window n, e (a + tiny (n+j)) χ := by
  simp [windowPoly, Finset.expect]

theorem norm_windowPoly_le (a : Ω) (n : ℕ) (χ : X Ω) : ‖windowPoly a n χ‖ ≤ 1 := by
  rw [windowPoly_apply]
  exact (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le (window_nonempty n) fun j _ ↦ (norm_e ..).le)

theorem windowPoly_translate (a : Ω) (n : ℕ) (χ : X Ω) :
    windowPoly a n χ = e a χ * windowPoly 0 n χ := by
  simp [windowPoly_apply, Finset.expect_eq_sum_div_card, e_add, Finset.mul_sum, mul_div_assoc']

theorem windowPoly_phys (a : Ω) {χ : X Ω} (hχ : Continuous χ.val) :
    Tendsto (fun n ↦ windowPoly a n χ) atTop (𝓝 (e a χ)) := by
  have hc : Continuous (fun z : Ω ↦ e z χ) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp hχ)
  have ht : Tendsto (fun j ↦ e (a + tiny j) χ) atTop (𝓝 (e a χ)) :=
    hc.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add tiny_tendsto)
  rw [Metric.tendsto_nhds] at ht ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht (ε/2) (half_pos hε))
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [dist_eq_norm, windowPoly_apply, ← Finset.expect_const (window_nonempty n) (e a χ),
    ← Finset.expect_sub_distrib]
  apply lt_of_le_of_lt ((RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le (window_nonempty n) _)) (half_lt_self hε)
  exact fun j _ ↦ by simpa only [dist_eq_norm] using (hN (n+j) (by omega)).le

private theorem haar_norm_window (n : ℕ) :
    ‖ContinuousMap.toLp 2 (haar Ω) ℂ (windowPoly 0 n)‖ = Real.sqrt (((n+1 : ℕ) : ℝ)⁻¹) := by
  let v (j : ℕ) := ContinuousMap.toLp 2 (haar Ω) ℂ (e (tiny (n+j)))
  have hv : Orthonormal ℂ v := orthonormal_e.comp _ (tiny_injective.comp (add_right_injective n))
  have hv' := hv.inner_sum (fun _ ↦ (1:ℂ)) (fun _ ↦ (1:ℂ)) (window n)
  have hh : ‖∑ j ∈ window n, v j‖ = Real.sqrt (n+1) := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    simpa [window] using congrArg (fun z : ℂ ↦ Real.sqrt z.re) hv'
  simp only [windowPoly, Finset.expect, zero_add, ← NNRat.cast_smul_eq_nnqsmul ℂ, map_smul, map_sum, norm_smul]
  rw [NNRat.cast_inv, NNRat.cast_natCast, norm_inv, Complex.norm_natCast]
  change ((window n).card : ℝ)⁻¹ * ‖∑ j ∈ window n, v j‖ = _
  rw [hh]; simp only [window, Finset.card_range, Nat.cast_add_one, Real.sqrt_inv]
  have hs := Real.mul_self_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
  have hp : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  field_simp; nlinarith

/-- A subsequence of the *same* windows, independent even of the law. -/
theorem exists_windows : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ᵐ χ ∂haar Ω, Tendsto (fun n ↦ windowPoly 0 (φ n) χ) atTop (𝓝 0) := by
  have ht : Tendsto (fun n ↦ ContinuousMap.toLp 2 (haar Ω) ℂ (windowPoly 0 n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [haar_norm_window]
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
  obtain ⟨φ,hφ,h⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨φ,hφ,?_⟩
  filter_upwards [h, Lp.coeFn_zero ℂ 2 (haar Ω), ae_all_iff.mpr
    (fun n ↦ (windowPoly 0 (φ n)).coeFn_toLp (p := 2) (𝕜 := ℂ) (haar Ω))] with χ hx hz he
  simpa only [he, hz, Pi.zero_apply] using hx

theorem haar_ae_nonphys : ∀ᵐ χ ∂haar Ω, χ ∉ Phys := by
  obtain ⟨φ,hφ,h⟩ := exists_windows
  filter_upwards [h] with χ hx hχ
  have he := tendsto_nhds_unique hx ((windowPoly_phys 0 hχ).comp hφ.tendsto_atTop)
  simp at he

/-- The cut spectral vector (the definition works before using the split law). -/
def cut (ν : Measure (X Ω)) [IsFiniteMeasure ν] (a : Ω) : Lp ℂ 2 ν :=
  ((e a).memLp ν ℂ |>.indicator measurableSet_Phys).toLp _

theorem cut_ae (ν : Measure (X Ω)) [IsFiniteMeasure ν] (a : Ω) :
    ⇑(cut ν a) =ᵐ[ν] Phys.indicator (e a) := MemLp.coeFn_toLp _

theorem l2_bounded {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsFiniteMeasure ν]
    (f : ℕ → Lp ℂ 2 ν) (g : Lp ℂ 2 ν) (C : ℝ)
    (hb : ∀ n, ∀ᵐ x ∂ν, ‖f n x - g x‖ ≤ C)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) : Tendsto f atTop (𝓝 g) := by
  let F (n : ℕ) (x : S) := ⟪f n x - g x, f n x - g x⟫_ℂ
  have h := tendsto_integral_of_dominated_convergence (μ := ν) (F := F) (f := fun _ ↦ (0:ℂ))
    (fun _ ↦ C*C) (fun n ↦ ((Lp.aestronglyMeasurable (f n)).sub (Lp.aestronglyMeasurable g)).inner
      ((Lp.aestronglyMeasurable (f n)).sub (Lp.aestronglyMeasurable g))) (integrable_const _)
    (fun n ↦ (hb n).mono fun x hx ↦ (norm_inner_le_norm _ _).trans (mul_self_le_mul_self (norm_nonneg _) hx))
    (ht.mono fun x hx ↦ by
      have hd := hx.sub (tendsto_const_nhds (x := g x))
      simpa only [F, sub_self, inner_zero_right] using hd.inner (𝕜 := ℂ) hd)
  have he (n) : ∫ x, F n x ∂ν = ⟪f n - g, f n - g⟫_ℂ := by
    rw [L2.inner_def]; apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (f n) g] with x hx; rw [hx]; rfl
  simp only [he, integral_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]; simp_rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  change Tendsto (fun n ↦ √(⟪f n-g, f n-g⟫_ℂ).re) atTop (𝓝 0)
  simpa only [Function.comp_def,Complex.zero_re, Real.sqrt_zero] using (Real.continuous_sqrt.comp Complex.continuous_re).continuousAt.tendsto.comp h

/-- Strong limit on a classified spectrum. No prior mutual singularity assumption. -/
theorem windows_cut (ν : Measure (X Ω)) [IsFiniteMeasure ν] (hs : Split ν) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hw : ∀ᵐ χ ∂haar Ω, Tendsto (fun n ↦ windowPoly 0 (φ n) χ) atTop (𝓝 0))
    (a : Ω) : Tendsto (fun n ↦ ContinuousMap.toLp 2 ν ℂ (windowPoly a (φ n))) atTop (𝓝 (cut ν a)) := by
  obtain ⟨c,ρ,hν,hρ⟩ := hs
  have hpoint : ∀ᵐ χ ∂ν, Tendsto (fun n ↦ windowPoly a (φ n) χ) atTop (𝓝 (Phys.indicator (e a) χ)) := by
    rw [hν, ae_add_measure_iff]; constructor
    · apply Measure.ae_smul_measure _ c
      filter_upwards [hw, haar_ae_nonphys] with χ hx hχ
      simpa only [indicator_of_notMem hχ, windowPoly_translate a, mul_zero] using
        (tendsto_const_nhds (x := e a χ)).mul hx
    · filter_upwards [hρ] with χ hχ
      rw [indicator_of_mem (show χ ∈ Phys from hχ)]
      exact (windowPoly_phys a hχ).comp hφ.tendsto_atTop
  have he := ae_all_iff.mpr (fun n ↦ (windowPoly a (φ n)).coeFn_toLp (p := 2) (𝕜 := ℂ) ν)
  apply l2_bounded _ _ _ 2
  · intro n; filter_upwards [he, cut_ae ν a] with χ hx hg
    rw [hx,hg]; apply (norm_sub_le ..).trans
    have hc : ‖Phys.indicator (e a) χ‖ ≤ 1 := by by_cases h : χ ∈ Phys <;> simp [indicator, h]
    linarith [norm_windowPoly_le a (φ n) χ]
  · filter_upwards [he,cut_ae ν a,hpoint] with χ hx hg ht; simpa only [hx,hg] using ht

end HNWork.Reconstruct

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.DSlope

/-!
# Fourier-pairing helpers for a bounded Laplace Tauberian argument

This file is independent of the Erdős problem and does not import `Submission.Spec`.
Mathlib's Fourier convention is `exp (-2 * π * I * t * ξ)`.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology FourierTransform NNReal

namespace Newman

/-- Modulating a frequency-side test function translates its Fourier transform. -/
lemma fourier_modulation (φ : ℝ → ℂ) (x t : ℝ) :
    𝓕 (fun ξ : ℝ ↦ 𝐞 (-(ξ * x)) • φ ξ) t = 𝓕 φ (t + x) := by
  simp only [Real.fourier_real_eq, smul_smul, ← AddChar.map_add_eq_mul]
  congr 1
  funext ξ
  congr 2
  ring

/-- Fubini's Fourier pairing identity, with a translated test kernel. -/
lemma integral_mul_fourier_add {f φ : ℝ → ℂ} (hf : Integrable f)
    (hφ : Integrable φ) (x : ℝ) :
    (∫ t : ℝ, f t * 𝓕 φ (t + x)) = 𝓕 (fun ξ : ℝ ↦ 𝓕 f ξ * φ ξ) x := by
  let φx : ℝ → ℂ := fun ξ ↦ 𝐞 (-(ξ * x)) • φ ξ
  have hφx : Integrable φx := by
    simpa [φx, RCLike.inner_apply, mul_comm] using
      (Real.fourierIntegral_convergent_iff x).mpr hφ
  have hpair := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hφx
  have hpair' : (∫ ξ : ℝ, 𝓕 f ξ * φx ξ) =
      ∫ t : ℝ, f t * 𝓕 φx t := by
    simpa [Real.fourier_eq, VectorFourier.fourierIntegral] using hpair
  simp_rw [← fourier_modulation φ x]
  change (∫ t : ℝ, f t * 𝓕 φx t) = _
  rw [← hpair', Real.fourier_real_eq]
  congr 1
  funext ξ
  simp only [φx, Circle.smul_def, smul_eq_mul]
  ring

/-- A pointwise Fourier boundary limit determines translated pairings against a test
function. The uniform frequency bound is only needed after multiplication by `φ`;
in the Laplace application it follows from continuity on a compact strip. -/
lemma pairing_eq_of_dominated_approx
    {f B φ : ℝ → ℂ} {F : ℕ → ℝ → ℂ} {w : ℝ → ℝ} {D : ℝ}
    (hF : ∀ n, Integrable (F n))
    (hlim : ∀ t, Tendsto (fun n ↦ F n t) atTop (𝓝 (f t)))
    (hbound : ∀ n t, ‖F n t‖ ≤ w t)
    (hφ : Integrable φ)
    (hB : ∀ ξ, Tendsto (fun n ↦ 𝓕 (F n) ξ) atTop (𝓝 (B ξ)))
    (hBbound : ∀ n ξ, ‖𝓕 (F n) ξ * φ ξ‖ ≤ D * ‖φ ξ‖)
    (x : ℝ) (hkernel : Integrable (fun t : ℝ ↦ w t * ‖𝓕 φ (t + x)‖)) :
    (∫ t : ℝ, f t * 𝓕 φ (t + x)) = 𝓕 (fun ξ : ℝ ↦ B ξ * φ ξ) x := by
  have hφcont : Continuous (𝓕 φ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hφ
  have hk : Continuous (fun t : ℝ ↦ 𝓕 φ (t + x)) :=
    hφcont.comp (continuous_id.add continuous_const)
  have hleft : Tendsto (fun n ↦ ∫ t : ℝ, F n t * 𝓕 φ (t + x)) atTop
      (𝓝 (∫ t : ℝ, f t * 𝓕 φ (t + x))) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ w t * ‖𝓕 φ (t + x)‖)
      (fun n ↦ (hF n).1.mul hk.aestronglyMeasurable) hkernel ?_ ?_
    · intro n
      exact ae_of_all _ fun t ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbound n t) (norm_nonneg _)
    · exact ae_of_all _ fun t ↦ (hlim t).mul_const _
  have hright : Tendsto (fun n ↦ ∫ ξ : ℝ, 𝐞 (-(ξ * x)) • (𝓕 (F n) ξ * φ ξ)) atTop
      (𝓝 (∫ ξ : ℝ, 𝐞 (-(ξ * x)) • (B ξ * φ ξ))) := by
    refine tendsto_integral_of_dominated_convergence (fun ξ ↦ D * ‖φ ξ‖)
      ?_ (hφ.norm.const_mul D) ?_ ?_
    · intro n
      have hcont : Continuous (𝓕 (F n)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          continuous_inner (hF n)
      exact (Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable.smul
        (hcont.aestronglyMeasurable.mul hφ.1)
    · exact fun n ↦ ae_of_all _ fun ξ ↦ by simpa using hBbound n ξ
    · exact ae_of_all _ fun ξ ↦ ((hB ξ).mul_const _).const_smul _
  have hright' : Tendsto (fun n ↦ 𝓕 (fun ξ : ℝ ↦ 𝓕 (F n) ξ * φ ξ) x) atTop
      (𝓝 (𝓕 (fun ξ : ℝ ↦ B ξ * φ ξ) x)) := by
    simpa only [← Real.fourier_real_eq] using hright
  exact tendsto_nhds_unique hleft (hright'.congr (fun n ↦
    (integral_mul_fourier_add (hF n) hφ x).symm))

/-- Specialization of the dominated pairing identity to uniformly bounded approximants. -/
lemma pairing_eq_of_bounded_approx
    {f B φ : ℝ → ℂ} {F : ℕ → ℝ → ℂ} {C D : ℝ}
    (hF : ∀ n, Integrable (F n))
    (hlim : ∀ t, Tendsto (fun n ↦ F n t) atTop (𝓝 (f t)))
    (hbound : ∀ n t, ‖F n t‖ ≤ C)
    (hφ : Integrable φ) (hφhat : Integrable (𝓕 φ))
    (hB : ∀ ξ, Tendsto (fun n ↦ 𝓕 (F n) ξ) atTop (𝓝 (B ξ)))
    (hBbound : ∀ n ξ, ‖𝓕 (F n) ξ * φ ξ‖ ≤ D * ‖φ ξ‖)
    (x : ℝ) :
    (∫ t : ℝ, f t * 𝓕 φ (t + x)) = 𝓕 (fun ξ : ℝ ↦ B ξ * φ ξ) x :=
  pairing_eq_of_dominated_approx hF hlim hbound hφ hB hBbound x
    ((hφhat.comp_add_right x).norm.const_mul C)

/-- The weighted form also applies to polynomially growing functions paired with
Schwartz kernels. In particular it is suitable for a primitive of a bounded function. -/
theorem tendsto_pairing_of_dominated_approx
    {f B φ : ℝ → ℂ} {F : ℕ → ℝ → ℂ} {w : ℝ → ℝ} {D : ℝ}
    (hF : ∀ n, Integrable (F n))
    (hlim : ∀ t, Tendsto (fun n ↦ F n t) atTop (𝓝 (f t)))
    (hbound : ∀ n t, ‖F n t‖ ≤ w t)
    (hφ : Integrable φ)
    (hB : ∀ ξ, Tendsto (fun n ↦ 𝓕 (F n) ξ) atTop (𝓝 (B ξ)))
    (hBbound : ∀ n ξ, ‖𝓕 (F n) ξ * φ ξ‖ ≤ D * ‖φ ξ‖)
    (hkernel : ∀ x : ℝ, Integrable (fun t : ℝ ↦ w t * ‖𝓕 φ (t + x)‖)) :
    Tendsto (fun x : ℝ ↦ ∫ t : ℝ, f t * 𝓕 φ (t + x)) (cocompact ℝ) (𝓝 0) := by
  simpa only [pairing_eq_of_dominated_approx hF hlim hbound hφ hB hBbound _ (hkernel _)] using
    Real.zero_at_infty_fourier (fun ξ : ℝ ↦ B ξ * φ ξ)

/-- A bounded approximation whose Fourier transforms have a locally bounded boundary
limit has vanishing translated pairings against every admissible band-limited kernel. -/
theorem tendsto_pairing_of_bounded_approx
    {f B φ : ℝ → ℂ} {F : ℕ → ℝ → ℂ} {C D : ℝ}
    (hF : ∀ n, Integrable (F n))
    (hlim : ∀ t, Tendsto (fun n ↦ F n t) atTop (𝓝 (f t)))
    (hbound : ∀ n t, ‖F n t‖ ≤ C)
    (hφ : Integrable φ) (hφhat : Integrable (𝓕 φ))
    (hB : ∀ ξ, Tendsto (fun n ↦ 𝓕 (F n) ξ) atTop (𝓝 (B ξ)))
    (hBbound : ∀ n ξ, ‖𝓕 (F n) ξ * φ ξ‖ ≤ D * ‖φ ξ‖) :
    Tendsto (fun x : ℝ ↦ ∫ t : ℝ, f t * 𝓕 φ (t + x)) (cocompact ℝ) (𝓝 0) := by
  simpa only [pairing_eq_of_bounded_approx hF hlim hbound hφ hφhat hB hBbound] using
    Real.zero_at_infty_fourier (fun ξ : ℝ ↦ B ξ * φ ξ)

/-- The one-sided Laplace transform; values of `g` at nonpositive arguments do not matter. -/
def laplace (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t : ℝ in Set.Ioi 0, Complex.exp (-s * t) * g t

/-- An exponentially damped function, extended by zero to the negative half-line. -/
def abel (g : ℝ → ℂ) (a : ℝ) : ℝ → ℂ :=
  (Set.Ioi 0).indicator (fun t : ℝ ↦ Complex.exp (-(a : ℂ) * t) * g t)

lemma integrable_abel {g : ℝ → ℂ} {a C : ℝ} (ha : 0 < a)
    (hgm : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hbound : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ C) : Integrable (abel g a) := by
  apply IntegrableOn.integrable_indicator (s := Set.Ioi 0) _ measurableSet_Ioi
  have h_exp := integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) (0 : ℝ)
  refine (h_exp.mul_const C).mono' ?_ ?_
  · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul hgm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, mul_zero,
      sub_zero]
    exact mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_pos _).le

lemma norm_abel_le {g : ℝ → ℂ} {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hbound : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ C) (t : ℝ) : ‖abel g a t‖ ≤ C := by
  by_cases ht : 0 < t
  · simp only [abel, Set.indicator_of_mem (show t ∈ Set.Ioi 0 from ht), norm_mul, Complex.norm_exp,
      Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, mul_zero, sub_zero]
    have h_exp : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_right h_exp (norm_nonneg _)).trans (by simpa using hbound t ht)
  · simpa [abel, Set.indicator_of_notMem (show t ∉ Set.Ioi 0 from ht)] using hC

lemma fourier_abel (g : ℝ → ℂ) (a ξ : ℝ) :
    𝓕 (abel g a) ξ = laplace g ((a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) := by
  rw [Real.fourier_real_eq]
  change (∫ t : ℝ, (𝐞 (-(t * ξ)) : ℂ) * abel g a t) =
    ∫ t : ℝ in Set.Ioi 0,
      Complex.exp (-((a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) * t) * g t
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp only [abel, Set.indicator_of_mem ht]
    rw [Real.fourierChar_apply, ← mul_assoc, ← Complex.exp_add]
    congr 1
    congr 1
    push_cast
    ring
  · simp [abel, Set.indicator_of_notMem ht]

/-- The compact-frequency form of the bounded Laplace Tauberian theorem.

Only continuity of the boundary extension is needed: a bounded measurable function
on the positive half-line pairs to zero at infinity against every integrable Fourier
kernel whose frequency-side function is integrable and compactly supported.
-/
theorem tendsto_pairing_of_laplace_boundary
    {g : ℝ → ℂ} {G : ℂ → ℂ} {C : ℝ} {φ : ℝ → ℂ}
    (hgm : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hbound : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ C)
    (hGc : ContinuousOn G {s : ℂ | 0 ≤ s.re})
    (hGeq : ∀ s : ℂ, 0 < s.re → laplace g s = G s)
    (hφ : Integrable φ) (hφhat : Integrable (𝓕 φ)) (hφcs : HasCompactSupport φ) :
    Tendsto (fun x : ℝ ↦ ∫ t : ℝ in Set.Ioi 0, g t * 𝓕 φ (t - x)) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ha_pos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ha_le (n : ℕ) : a n ≤ 1 := by
    dsimp [a]
    rw [one_div, inv_le_one₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha_lim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let z : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (2 * Real.pi * p.2 : ℝ) * Complex.I
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hz_mem (u v : ℝ) (hu : 0 ≤ u) : z (u, v) ∈ {s : ℂ | 0 ≤ s.re} := by
    simpa [z] using hu
  have hstrip : ContinuousOn (G ∘ z) (Set.Icc (0 : ℝ) 1 ×ˢ tsupport φ) := by
    apply hGc.comp hz.continuousOn
    intro p hp
    exact hz_mem _ _ hp.1.1
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod hφcs.isCompact).exists_bound_of_continuousOn hstrip
  have hF (n : ℕ) : Integrable (abel g (a n)) := integrable_abel (ha_pos n) hgm hbound
  have hlim (t : ℝ) : Tendsto (fun n ↦ abel g (a n) t) atTop
      (𝓝 ((Set.Ioi 0).indicator g t)) := by
    by_cases ht : 0 < t
    · simp only [abel, Set.indicator_of_mem (show t ∈ Set.Ioi 0 from ht)]
      simpa using ((ha_lim.ofReal.neg.mul_const (t : ℂ)).cexp.mul_const (g t))
    · simp only [abel, Set.indicator_of_notMem (show t ∉ Set.Ioi 0 from ht)]
      exact tendsto_const_nhds
  have hC : 0 ≤ C := (norm_nonneg (g 1)).trans (hbound 1 zero_lt_one)
  have hFbound (n : ℕ) (t : ℝ) : ‖abel g (a n) t‖ ≤ C :=
    norm_abel_le (ha_pos n).le hC hbound t
  have hFourier (n : ℕ) (ξ : ℝ) : 𝓕 (abel g (a n)) ξ = G (z (a n, ξ)) := by
    rw [fourier_abel]
    exact hGeq _ (by simpa [z] using ha_pos n)
  have hB (ξ : ℝ) : Tendsto (fun n ↦ 𝓕 (abel g (a n)) ξ) atTop (𝓝 (G (z (0, ξ)))) := by
    simp_rw [hFourier]
    apply (hGc _ (hz_mem 0 ξ le_rfl)).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun n ↦ hz_mem _ _ (ha_pos n).le)⟩
    exact hz.continuousAt.tendsto.comp (ha_lim.prodMk_nhds tendsto_const_nhds)
  have hBbound (n : ℕ) (ξ : ℝ) : ‖𝓕 (abel g (a n)) ξ * φ ξ‖ ≤ D * ‖φ ξ‖ := by
    by_cases hφξ : φ ξ = 0
    · simp [hφξ]
    · rw [norm_mul, hFourier]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact hD (a n, ξ) ⟨⟨(ha_pos n).le, ha_le n⟩, subset_tsupport φ hφξ⟩
  have h := tendsto_pairing_of_bounded_approx hF hlim hFbound hφ hφhat hB hBbound
  have h' := (h.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot
  apply h'.congr
  intro x
  change (∫ t : ℝ, (Set.Ioi 0).indicator g t * 𝓕 φ (t + -x)) = _
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  funext t
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp [Set.indicator_of_mem ht, sub_eq_add_neg]
  · simp [Set.indicator_of_notMem ht]

end Newman

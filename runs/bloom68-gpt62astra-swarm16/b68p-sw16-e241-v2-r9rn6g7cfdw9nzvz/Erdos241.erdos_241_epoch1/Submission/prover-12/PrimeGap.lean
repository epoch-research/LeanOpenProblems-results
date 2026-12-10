import Submission.GapKernel
import Submission.GapSeries
import Submission.GapPole

/-! # A prime in each fixed proportional interval, eventually

Smooth the Dirichlet series of the primes against a band-limited minorant in the logarithmic
coordinate. On taking the boundary value, the unit pole contributes a positive main term and
the Fourier transform of the continuous remainder tends to zero.
-/

open Filter MeasureTheory Set FourierTransform SchwartzMap
open scoped Real Topology

namespace PrimeGap

private noncomputable def z (σ t : ℝ) : ℂ := (1 + σ : ℝ) + 2 * π * Complex.I * t

private lemma z_re (σ t : ℝ) : (z σ t).re = 1 + σ := by
  simp [z, Complex.add_re, Complex.mul_re, Complex.mul_im]

private noncomputable def amp (g : 𝓢(ℝ, ℂ)) (u t : ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * t * u) * g t

private lemma amp_c (g : 𝓢(ℝ, ℂ)) (u : ℝ) : Continuous (amp g u) := by unfold amp; fun_prop

private noncomputable def remInt (g : 𝓢(ℝ, ℂ)) (u σ : ℝ) :=
  ∫ t : ℝ, amp g u t * GapSeries.H (z σ t)

private lemma remInt_cts (g : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport (g : ℝ → ℂ)) (u : ℝ) :
    ContinuousOn (remInt g u) (Ici 0) := by
  apply continuousOn_integral_of_compact_support hc
  · change ContinuousOn (fun v : ℝ × ℝ ↦ amp g u v.2 * GapSeries.H (z v.1 v.2)) _
    apply ((amp_c g u).comp continuous_snd).continuousOn.mul
    refine GapSeries.continuousOn_H.comp (f := fun x : ℝ × ℝ ↦ z x.1 x.2) ?_ ?_
    · unfold z
      fun_prop
    · intro x hx
      change 1 ≤ (z x.1 x.2).re
      rw [z_re]
      exact le_add_of_nonneg_right hx.1
  · intro σ t hσ ht
    simp [amp, image_eq_zero_of_notMem_tsupport ht]

private lemma int_rem (g : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport (g : ℝ → ℂ)) (u : ℝ) (σ : ℝ) (hs : 0 ≤ σ) :
    Integrable (fun t : ℝ ↦ amp g u t * GapSeries.H (z σ t)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · refine (amp_c g u).mul (GapSeries.continuousOn_H.comp_continuous (f := z σ) ?_ ?_)
    · unfold z; fun_prop
    · intro t; change 1 ≤ (z σ t).re; simpa [z_re] using hs
  · exact (show HasCompactSupport (amp g u) from hc.mul_left).mul_right

private lemma int_pole (g : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport (g : ℝ → ℂ)) (u : ℝ) (σ : ℝ) (hs : 0 < σ) :
    Integrable (fun t : ℝ ↦ amp g u t / ((σ : ℂ) + 2 * π * Complex.I * t)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · refine (amp_c g u).div (by fun_prop) fun t h ↦ hs.ne' ?_
    simpa [Complex.add_re, Complex.mul_re, Complex.mul_im] using congrArg Complex.re h
  · simp_rw [div_eq_mul_inv]
    exact (show HasCompactSupport (amp g u) from hc.mul_left).mul_right

private lemma boundary_le (g : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport (g : ℝ → ℂ)) (u : ℝ)
    (hp : ∀ p : ℕ, p.Prime → (𝓕 g (Real.log p - u)).re ≤ 0) :
    (remInt g u 0 + ∫ y : ℝ in Ici (-u), 𝓕 g y).re ≤ 0 := by
  have hr : Tendsto (remInt g u) (𝓝[>] 0) (𝓝 (remInt g u 0)) :=
    ((remInt_cts g hc u 0 (by simp)).mono (Ioi_subset_Ici_self)).tendsto
  have H := (Complex.continuous_re.tendsto _).comp (hr.add (GapPole.tendsto_integral_pole g u))
  refine le_of_tendsto H ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi 0)] with σ hσ
  have h := GapSeries.smoothed_nonpos g u σ hσ hp
  change ((∫ t : ℝ, amp g u t * GapSeries.H (z σ t)) +
    ∫ t : ℝ, amp g u t / ((σ : ℂ) + 2 * π * Complex.I * t)).re ≤ 0
  rw [←integral_add (int_rem g hc u σ hσ.le) (int_pole g hc u σ hσ)]
  simpa only [amp, z, mul_add, mul_one_div, ← mul_div_assoc, mul_one] using h

private lemma remInt_decay (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun u : ℝ ↦ remInt g u 0) atTop (𝓝 0) := by
  let h := fun t : ℝ ↦ g t * GapSeries.H (z 0 t)
  have hf := ((Real.zero_at_infty_fourier h).mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot
  apply hf.congr
  intro u
  rw [Function.comp_apply, Real.fourier_real_eq_integral_exp_smul, remInt]
  apply integral_congr_ae
  filter_upwards with t
  simp only [amp, h, smul_eq_mul, mul_assoc]
  congr 2
  push_cast
  ring

/-- The set of logarithms of primes eventually intersects every translated open interval
of radius `δ`. -/
theorem eventually_prime_log_near {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ |Real.log p - u| < δ := by
  obtain ⟨g, hc, hpos, hs⟩ := GapKernel.exists_gap_kernel δ hδ
  have h := (Complex.continuous_re.tendsto _).comp ((remInt_decay g).add (GapPole.tendsto_integral_fourier_tail g))
  rw [zero_add] at h
  filter_upwards [h.eventually (lt_mem_nhds hpos)] with u hu
  by_contra! hn
  exact (boundary_le g hc u (fun p hp ↦ hs _ (hn p hp))).not_gt hu

/-- A proportional-gap theorem for primes: for each fixed `c < 1`, all sufficiently
large `x` admit a prime in `(cx, x)`. -/
theorem eventually_exists_prime_between {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ c * x < p ∧ (p : ℝ) < x := by
  let δ := -Real.log c / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith [Real.log_neg h0 h1]
  have h := eventually_prime_log_near hδ
  have ht : Tendsto (fun x : ℝ ↦ Real.log x - δ) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-δ) Real.tendsto_log_atTop
  filter_upwards [ht.eventually h, eventually_gt_atTop (0:ℝ)] with x hx hx0
  rcases hx with ⟨p, hp, hpabs⟩
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [abs_lt] at hpabs
  dsimp only [δ] at hpabs
  refine ⟨p, hp, ?_, ?_⟩
  · apply (Real.log_lt_log_iff (mul_pos h0 hx0) hp0).mp
    rw [Real.log_mul h0.ne' hx0.ne']
    linarith
  · apply (Real.log_lt_log_iff hp0 hx0).mp
    linarith

end PrimeGap

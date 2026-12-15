import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A kernel with compact frequency support and a comparison localizing it to a short interval. -/

noncomputable section
namespace Erdos972.Analytic

open MeasureTheory Set

/-- The Fourier transform of the triangular window (up to constants). -/
def K (u : ℝ) : ℝ := ∫ t in (0:ℝ)..1, (1-t)*Real.cos (u*t)

@[fun_prop] lemma continuous_K : Continuous K := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun u t => (1-t)*Real.cos (u*t)) (by unfold Function.uncurry; fun_prop) continuous_const

@[simp] lemma K_zero : K 0 = 1/2 := by
  simp only [K, zero_mul, Real.cos_zero, mul_one]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, integral_id]
  norm_num

@[simp] lemma K_neg (u : ℝ) : K (-u) = K u := by simp [K]

lemma K_identity (u : ℝ) : u^2 * K u = 1 - Real.cos u := by
  let F (t : ℝ) := (1-t)*u*Real.sin (u*t) - Real.cos (u*t)
  have h (x : ℝ) : HasDerivAt F (u^2 * ((1-x)*Real.cos (u*x))) x := by
    have h₀ := (hasDerivAt_id' x).const_mul u
    convert ((((hasDerivAt_id' x).const_sub 1).mul_const u).mul h₀.sin).sub h₀.cos using 1
    all_goals first | rfl | ring
  rw [K, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [F]; ring

lemma K_nonneg (u : ℝ) : 0 ≤ K u := by
  by_cases h : u = 0
  · rw [h,K_zero]; norm_num
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero h)
  rw [K_identity]
  exact sub_nonneg.mpr (Real.cos_le_one _)

lemma K_le (u : ℝ) : K u ≤ 1 := by
  have h := intervalIntegral.integral_mono_on (f := fun t => (1-t)*Real.cos (u*t))
    (g := fun _ => (1:ℝ)) zero_le_one (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop) (fun t ht =>
      (mul_le_of_le_one_right (sub_nonneg.mpr ht.2) (Real.cos_le_one _)).trans (sub_le_self _ ht.1))
    (μ := volume)
  simpa [K] using h

lemma K_integrable : Integrable K := by
  have h₁ : IntegrableOn K (Ioi 1) := by
    have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one
    refine Integrable.mono' (Integrable.const_mul h 2) continuous_K.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (K_nonneg _), Real.rpow_neg hu'.le,
      Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, K_identity]
    linarith [Real.neg_one_le_cos u]
  have h₂ : IntegrableOn K (Iio (-1)) := by
    have h : IntegrableOn K (Ioi (-(-1))) := by rwa [neg_neg]
    simpa using h.comp_neg_Iio
  have h₃ : IntegrableOn K (Icc (-1) 1) := continuous_K.integrableOn_Icc
  apply integrableOn_univ.mp
  apply (h₁.union (h₂.union h₃)).mono_set
  simp only [Set.subset_def, mem_univ, mem_union, mem_Ioi, mem_Iio, mem_Icc, true_implies]
  intro x
  rcases le_or_gt x 1 with hx | hx
  · exact Or.inr ((lt_or_ge x (-1)).imp_right fun hg => ⟨hg,hx⟩)
  · exact Or.inl hx

def mass := ∫ u : ℝ, K u

lemma mass_pos : 0 < mass :=
  integral_pos_of_integrable_nonneg_nonzero continuous_K K_integrable K_nonneg
    (x := 0) (by rw [K_zero]; norm_num)

lemma K_local {h ε u : ℝ} (he : 0 < ε) (hh : h*ε = Real.pi) (H : ℝ)
    (hu : ε ≤ |u|) :
    H^2 * K (H*u) ≤ 4 * h^2 * (K (h*u) + K (h*(u+ε))) := by
  have h₀ : u ≠ 0 := abs_pos.mp (he.trans_le hu)
  have h₁ : (u+ε)^2 ≤ 4*u^2 := by
    have h₂ : |u+ε| ≤ 2*|u| := by
      linarith [abs_add_le u ε, abs_of_pos he]
    have := sq_le_sq.mpr (h₂.trans (le_abs_self _))
    nlinarith [sq_abs u]
  have h₂ := K_identity (h*(u+ε))
  rw [mul_pow h, mul_add h, hh, Real.cos_add_pi] at h₂
  rw [← hh, ← mul_add] at h₂
  have h₃ := K_identity (h*u)
  rw [mul_pow] at h₃
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero h₀)
  have h₄ := K_identity (H*u)
  rw [mul_pow] at h₄
  linarith only [h₂,h₃,h₄,Real.neg_one_le_cos (H*u), Real.cos_le_one (h*u),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (sq_nonneg h))
      (K_nonneg (h*(u+ε)))]

end Erdos972.Analytic

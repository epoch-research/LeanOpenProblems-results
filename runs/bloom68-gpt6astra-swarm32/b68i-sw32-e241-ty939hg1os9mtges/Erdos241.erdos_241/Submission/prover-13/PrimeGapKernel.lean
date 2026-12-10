import Mathlib

/-! Sinc-square kernel facts for bounded Laplace Tauberian smoothing. Lean-verified by prover-10/subagent. -/

open MeasureTheory Filter Topology

namespace PrimeGapResearch

lemma mul_sinc (x : ℝ) : x * Real.sinc x = Real.sin x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx]
    field_simp

lemma sinc_sq_bound (x : ℝ) : Real.sinc x ^ 2 ≤ 2 * (1 + x ^ 2)⁻¹ := by
  have h₁ : Real.sinc x ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one x)
  have h₂ := Real.sin_sq_le_one x
  have h₃ := congrArg (fun y : ℝ => y ^ 2) (mul_sinc x)
  rw [mul_pow] at h₃
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith

lemma integrable_sinc_sq : Integrable (fun x : ℝ => Real.sinc x ^ 2) := by
  apply (integrable_inv_one_add_sq.const_mul 2).mono'
    (Real.continuous_sinc.pow 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.sinc x))]
      using sinc_sq_bound x

lemma integral_sinc_sq_pos : 0 < ∫ x : ℝ, Real.sinc x ^ 2 := by
  apply integral_pos_of_integrable_nonneg_nonzero (Real.continuous_sinc.pow 2)
    integrable_sinc_sq (fun _ => sq_nonneg _) (x := 0)
  simp

lemma integral_sinc_sq_scaled {R : ℝ} (hR : 0 < R) :
    (∫ x : ℝ, Real.sinc (R * x) ^ 2) = (∫ x : ℝ, Real.sinc x ^ 2) / R := by
  simpa only [abs_of_pos (inv_pos.mpr hR), smul_eq_mul, div_eq_mul_inv, mul_comm]
    using MeasureTheory.Measure.integral_comp_mul_left (fun x : ℝ => Real.sinc x ^ 2) R

lemma integral_exp_eq_sinc (R w : ℝ) :
    (∫ u in -R..R, Complex.exp ((u * w : ℝ) * Complex.I)) =
      2 * (R : ℂ) * Real.sinc (R * w) := by
  by_cases hw : w = 0
  · simp [hw]
    ring
  · rw [intervalIntegral.integral_comp_mul_right (fun t : ℝ => Complex.exp (t * Complex.I)) hw]
    rw [neg_mul, integral_exp_mul_I_eq_sinc]
    rw [Complex.real_smul]
    push_cast
    have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw
    field_simp [hwc]

lemma sinc_sq_spectral_representation {R : ℝ} (hR : R ≠ 0) (t : ℝ) :
    ((Real.sinc (R * t) ^ 2 : ℝ) : ℂ) =
      (1 / (4 * (R : ℂ) ^ 2)) *
        ∫ u in -R..R, ∫ v in -R..R,
          Complex.exp ((((u + v) * t : ℝ) : ℂ) * Complex.I) := by
  simp_rw [add_mul, Complex.ofReal_add, add_mul, Complex.exp_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    integral_exp_eq_sinc]
  push_cast
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  field_simp
  ring

/-- The positive finite total mass of the sinc-square kernel. -/
noncomputable def sincSqMass : ℝ := ∫ x : ℝ, Real.sinc x ^ 2

lemma sincSqMass_pos : 0 < sincSqMass := integral_sinc_sq_pos

/-- A positive, normalized rescaling of the sinc-square kernel. -/
noncomputable def sincKernel (R x : ℝ) : ℝ :=
  (R / sincSqMass) * Real.sinc (R * x) ^ 2

lemma sincKernel_nonneg {R : ℝ} (hR : 0 < R) (x : ℝ) : 0 ≤ sincKernel R x :=
  mul_nonneg (div_nonneg hR.le sincSqMass_pos.le) (sq_nonneg _)

lemma sincKernel_even (R x : ℝ) : sincKernel R (-x) = sincKernel R x := by
  simp [sincKernel, mul_neg]

lemma continuous_sincKernel (R : ℝ) : Continuous (sincKernel R) := by
  unfold sincKernel
  fun_prop

lemma integrable_sincKernel {R : ℝ} (hR : 0 < R) : Integrable (sincKernel R) := by
  exact (integrable_sinc_sq.comp_mul_left' hR.ne').const_mul _

lemma integral_sincKernel {R : ℝ} (hR : 0 < R) : (∫ x : ℝ, sincKernel R x) = 1 := by
  unfold sincKernel
  rw [integral_const_mul, integral_sinc_sq_scaled hR]
  change (R / sincSqMass) * (sincSqMass / R) = 1
  field_simp [hR.ne', sincSqMass_pos.ne']

lemma sincKernel_tail_eq {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ x in (Set.Icc (-δ) δ)ᶜ, sincKernel R x) =
      (2 / sincSqMass) * ∫ x in Set.Ioi (R * δ), Real.sinc x ^ 2 := by
  have hset : (Set.Icc (-δ) δ)ᶜ = Set.Iio (-δ) ∪ Set.Ioi δ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    grind
  rw [hset, setIntegral_union]
  · rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi δ (sincKernel R)]
    simp_rw [sincKernel_even]
    rw [← two_mul]
    unfold sincKernel
    rw [integral_const_mul, integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.sinc x ^ 2) δ hR]
    simp only [smul_eq_mul]
    field_simp [hR.ne', sincSqMass_pos.ne']
  · exact Set.disjoint_left.mpr (fun x hx hy ↦ (by
      have hx' : x < -δ := hx
      have hy' : δ < x := hy
      linarith))
  · exact measurableSet_Ioi
  · exact (integrable_sincKernel hR).integrableOn
  · exact (integrable_sincKernel hR).integrableOn

lemma tendsto_sincKernel_tail {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun R : ℝ ↦ ∫ x in (Set.Icc (-δ) δ)ᶜ, sincKernel R x)
      atTop (𝓝 0) := by
  have h := (tendsto_integral_Ioi_zero
    (μ := volume) (f := fun x : ℝ ↦ Real.sinc x ^ 2)
    (tendsto_id.atTop_mul_const hδ)).const_mul (2 / sincSqMass)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (sincKernel_tail_eq hR hδ.le).symm

lemma exists_sincKernel_small_tail {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ R : ℝ, 0 < R ∧
      (∫ x in (Set.Icc (-δ) δ)ᶜ, sincKernel R x) < τ := by
  obtain ⟨R, hR, htail⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and ((tendsto_sincKernel_tail hδ).eventually_lt_const hτ)).exists
  exact ⟨R, hR, htail⟩

end PrimeGapResearch

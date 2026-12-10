import Submission.HN.Circle
import Submission.HN.BesselIntegral

/-! # Fourier decay of the normalized circle measure -/

namespace HN

open Real MeasureTheory
open scoped RealInnerProductSpace

/-- Polar coordinates for the real inner product, also valid for `ξ = 0`. -/
private theorem inner_circleMap (R θ : ℝ) (ξ : ℂ) :
    inner ℝ (circleMap 0 R θ) ξ = R * ‖ξ‖ * cos (θ - ξ.arg) := by
  rw [real_inner_comm, Complex.inner]
  conv_lhs =>
    rw [← Complex.norm_mul_exp_arg_mul_I ξ, ← circleMap_zero, conj_circleMap_zero,
      circleMap_zero_mul, circleMap_zero_re, ← sub_eq_add_neg]

/-- Rotating the angle by `arg ξ` removes the direction of the frequency, leaving
exactly the positive-sign phase with parameter `2π R ‖ξ‖`. -/
theorem circleSymbol_eq_cosineIntegral (R : ℝ) (ξ : ℂ) :
    circleSymbol R ξ = (2 * π)⁻¹ • ∫ θ in 0..2 * π, Bessel.phase (2 * π * (R * ‖ξ‖)) θ := by
  rw [circleSymbol, circ, circleAverage_eq_integral_add ξ.arg]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [inner_circleMap, add_sub_cancel_right, Bessel.phase, mul_assoc]

@[simp] theorem circleSymbol_zero (R : ℝ) : circleSymbol R 0 = 1 := by
  simp [circleSymbol, circ, circleAverage_const]

private theorem two_pi_mul_norm_circleSymbol (R : ℝ) (ξ : ℂ) :
    2 * π * ‖circleSymbol R ξ‖ = ‖∫ θ in 0..2 * π, Bessel.phase (2 * π * (R * ‖ξ‖)) θ‖ := by
  rw [circleSymbol_eq_cosineIntegral, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr two_pi_pos.le),
    mul_inv_cancel_left₀ two_pi_pos.ne']

/-- The normalized average of a function of modulus one has norm at most one. -/
theorem norm_circleSymbol_le_one (R : ℝ) (ξ : ℂ) : ‖circleSymbol R ξ‖ ≤ 1 := by
  apply (mul_le_mul_iff_right₀ two_pi_pos).mp
  rw [two_pi_mul_norm_circleSymbol, mul_one]
  simpa using Bessel.norm_integral_phase_le_length (2 * π * (R * ‖ξ‖)) two_pi_pos.le

/-- High-frequency estimate for the normalized symbol. -/
theorem circleSymbol_decay {R : ℝ} {ξ : ℂ} (hs : 1 ≤ 2 * π * (R * ‖ξ‖)) :
    √(2 * π * (R * ‖ξ‖)) * ‖circleSymbol R ξ‖ ≤ 7 / 3 := by
  let s := 2 * π * (R * ‖ξ‖)
  apply (mul_le_mul_iff_right₀ two_pi_pos).mp
  calc
    2 * π * (√s * ‖circleSymbol R ξ‖) = √s * (2 * π * ‖circleSymbol R ξ‖) := mul_left_comm _ _ _
    _ = √s * ‖∫ θ in 0..2 * π, Bessel.phase s θ‖ := by rw [two_pi_mul_norm_circleSymbol]
    _ ≤ 2 * π + 8 := Bessel.cosineIntegral_decay hs
    _ ≤ 2 * π * (7 / 3) := by linarith [pi_gt_three]

/-- Squared Fourier decay of the normalized circle measure, uniform in the radius. -/
theorem circleSymbol_bound : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ ξ : ℂ,
    R * ‖ξ‖ * ‖circleSymbol R ξ‖ ^ 2 ≤ C := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro R hR ξ
  have hr : 0 ≤ R * ‖ξ‖ := mul_nonneg hR.le (norm_nonneg _)
  rcases le_total (R * ‖ξ‖) 1 with hlo | hhi
  · calc
      _ ≤ R * ‖ξ‖ * 1 ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_circleSymbol_le_one R ξ) 2) hr
      _ ≤ 1 := by simpa using hlo
  · let s := 2 * π * (R * ‖ξ‖)
    have hs : 1 ≤ s := hhi.trans (le_mul_of_one_le_left hr (by linarith [pi_gt_three]))
    have hdec : √s * ‖circleSymbol R ξ‖ ≤ 7 / 3 := circleSymbol_decay hs
    have hsq := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) (norm_nonneg _)) hdec 2
    rw [mul_pow, sq_sqrt (zero_le_one.trans hs)] at hsq
    apply (mul_le_mul_iff_right₀ two_pi_pos).mp
    calc
      _ = s * ‖circleSymbol R ξ‖ ^ 2 := by dsimp [s]; ring
      _ ≤ (7 / 3 : ℝ) ^ 2 := hsq
      _ ≤ 2 * π * 1 := by linarith [pi_gt_three]

end HN

import Submission.GPY.SiegelKernelIntegral
import Submission.GPY.SiegelWeightedSum

/-!
# Smoothed Perron inversion for an arbitrary Dirichlet series

On a starting line of absolute convergence, the eighth-order smoothing
kernel can be interchanged with the Dirichlet series over the whole real
line.  The result is exactly the finite positive-weight sum from
`SiegelWeightedSum`.  This is an unconditional analytic identity.
-/

open Complex Real Filter Finset Set MeasureTheory intervalIntegral
open scoped Topology BigOperators
set_option maxHeartbeats 12000000
namespace GPY.SiegelArithmeticInversion
open GPY.SiegelSmoothing GPY.SiegelKernelInversion GPY.SiegelKernelBounds
open GPY.SiegelKernelIntegral GPY.SiegelWeightedSum GPY.ArithmeticPerron

/-- The individual Dirichlet term times the smoothed inverse kernel. -/
noncomputable def smoothTerm (f : ℕ → ℂ) (β x c : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term f ((β : ℂ) + verticalLine c t) n *
    ((x : ℂ) ^ verticalLine c t * smoothKernel (verticalLine c t))

/-- A Dirichlet term has constant norm along a vertical line. -/
theorem norm_term_shifted_vertical (f : ℕ → ℂ) (β c t : ℝ) (n : ℕ) :
    ‖LSeries.term f ((β : ℂ) + verticalLine c t) n‖ =
      ‖LSeries.term f ((β + c : ℝ) : ℂ) n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  simp only [Complex.add_re, Complex.ofReal_re, verticalLine_re]

/-- Each individual smoothed summand is continuous. -/
theorem smoothTerm_continuous (f : ℕ → ℂ) (β x c : ℝ)
    (hx : 0 < x) (hc : 0 < c) (n : ℕ) : Continuous (smoothTerm f β x c n) := by
  by_cases hn : n = 0
  · subst n
    have heq : smoothTerm f β x c 0 = fun _ => 0 := by
      funext t
      simp [smoothTerm]
    rw [heq]
    exact continuous_const
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hline : Continuous (fun t : ℝ => (β : ℂ) + verticalLine c t) :=
      continuous_const.add (continuous_verticalLine c)
    have hnpow : Continuous (fun t : ℝ => (n : ℂ) ^ ((β : ℂ) + verticalLine c t)) :=
      (differentiable_id.const_cpow (Or.inl hn0)).continuous.comp hline
    have hnz : ∀ t : ℝ, (n : ℂ) ^ ((β : ℂ) + verticalLine c t) ≠ 0 :=
      fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)
    have hterm : Continuous (fun t : ℝ => LSeries.term f ((β : ℂ) + verticalLine c t) n) := by
      simp only [LSeries.term_of_ne_zero hn]
      exact continuous_const.div₀ hnpow hnz
    have hxpow : Continuous (fun t : ℝ => (x : ℂ) ^ verticalLine c t) :=
      (differentiable_id.const_cpow (Or.inl hx0)).continuous.comp (continuous_verticalLine c)
    exact hterm.mul (hxpow.mul (continuous_smoothKernel_vertical c hc))

/-- A height-uniform integrable majorant for each summand. -/
theorem norm_smoothTerm_le (f : ℕ → ℂ) (β x c : ℝ)
    (hx : 0 < x) (hc : 1 ≤ c) (n : ℕ) (t : ℝ) :
    ‖smoothTerm f β x c n t‖ ≤
      (‖LSeries.term f ((β + c : ℝ) : ℂ) n‖ * x ^ c * 2 ^ (9 : ℕ)) *
        (1 + t ^ 2)⁻¹ := by
  have hterm : 0 ≤ ‖LSeries.term f ((β + c : ℝ) : ℂ) n‖ := norm_nonneg _
  have hxpow : 0 ≤ x ^ c := Real.rpow_nonneg hx.le _
  have hkernel := norm_smoothKernel_right c t hc
  have hdecay := inv_one_add_abs_pow_nine_le t
  unfold smoothTerm
  rw [norm_mul, norm_mul, norm_term_shifted_vertical,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, verticalLine_re]
  calc
    _ ≤ ‖LSeries.term f ((β + c : ℝ) : ℂ) n‖ *
        (x ^ c * (2 ^ (9 : ℕ) / (1 + |t|) ^ 9)) := by
          gcongr
    _ = (‖LSeries.term f ((β + c : ℝ) : ℂ) n‖ * x ^ c * 2 ^ (9 : ℕ)) *
        ((1 + |t|) ^ 9)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdecay (by positivity)

/-- Every summand is integrable. -/
theorem smoothTerm_integrable (f : ℕ → ℂ) (β x c : ℝ)
    (hx : 0 < x) (hc : 1 ≤ c) (n : ℕ) : Integrable (smoothTerm f β x c n) := by
  let A : ℝ := ‖LSeries.term f ((β + c : ℝ) : ℂ) n‖ * x ^ c * 2 ^ (9 : ℕ)
  have hmajor : Integrable (fun t : ℝ => A * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul A
  refine hmajor.mono' (smoothTerm_continuous f β x c hx (by linarith) n).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (norm_smoothTerm_le f β x c hx hc n)

/-- The integrals of the summand norms form a summable family. -/
theorem summable_integral_norm_smoothTerm (f : ℕ → ℂ) (β x c : ℝ)
    (hx : 0 < x) (hc : 1 ≤ c) (hf : LSeriesSummable f ((β + c : ℝ) : ℂ)) :
    Summable (fun n : ℕ => ∫ t : ℝ, ‖smoothTerm f β x c n t‖) := by
  let J : ℝ := ∫ t : ℝ, (1 + t ^ 2)⁻¹
  let B : ℝ := x ^ c * 2 ^ (9 : ℕ) * J
  have hJ : 0 ≤ J := by
    dsimp [J]
    exact integral_nonneg (fun t => by positivity)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmajor : Summable (fun n : ℕ => B * ‖LSeries.term f ((β + c : ℝ) : ℂ) n‖) :=
    hf.norm.mul_left B
  apply hmajor.of_nonneg_of_le
  · intro n
    exact integral_nonneg (fun t => norm_nonneg _)
  · intro n
    let A : ℝ := ‖LSeries.term f ((β + c : ℝ) : ℂ) n‖ * x ^ c * 2 ^ (9 : ℕ)
    have hi : Integrable (fun t : ℝ => A * (1 + t ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul A
    have hmono := integral_mono (smoothTerm_integrable f β x c hx hc n).norm hi
      (norm_smoothTerm_le f β x c hx hc n)
    calc
      _ ≤ ∫ t : ℝ, A * (1 + t ^ 2)⁻¹ := hmono
      _ = B * ‖LSeries.term f ((β + c : ℝ) : ℂ) n‖ := by
        rw [MeasureTheory.integral_const_mul]
        dsimp [A, B, J]
        ring

/-- A nonzero Dirichlet term moves into the argument of the scalar smooth
inverse kernel. -/
theorem smoothTerm_eq_scalar (f : ℕ → ℂ) (β x c : ℝ) (hx : 0 < x)
    (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    smoothTerm f β x c n t = LSeries.term f (β : ℂ) n *
      ((((n : ℝ) / x)⁻¹ : ℝ) : ℂ) ^ verticalLine c t * smoothKernel (verticalLine c t) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hpow : (n : ℂ) ^ ((β : ℂ) + verticalLine c t) =
      (n : ℂ) ^ (β : ℂ) * (n : ℂ) ^ verticalLine c t :=
    Complex.cpow_add _ _ hn0
  have hquot : (((x / (n : ℝ) : ℝ) : ℂ) ^ verticalLine c t) =
      (x : ℂ) ^ verticalLine c t / (n : ℂ) ^ verticalLine c t := by
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le hnp.le]
    simp only [Complex.ofReal_natCast]
  have hinv : ((n : ℝ) / x)⁻¹ = x / n := by rw [inv_div]
  unfold smoothTerm
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, hpow, hinv, hquot]
  ring

/-- Integrating one coefficient produces the corresponding weighted term. -/
theorem smoothTerm_integral (f : ℕ → ℂ) (β x c : ℝ)
    (hx : 0 < x) (hc : 1 ≤ c) (n : ℕ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, smoothTerm f β x c n t) =
      weightedTerm f β x n := by
  by_cases hn : n = 0
  · subst n
    simp [smoothTerm, weightedTerm]
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have hv : 0 < (n : ℝ) / x := div_pos hnpos hx
    have hscalar := smooth_inverse_integral ((n : ℝ) / x) c hv hc
    have heq : (∫ t : ℝ, smoothTerm f β x c n t) =
        LSeries.term f (β : ℂ) n *
          ∫ t : ℝ, ((((n : ℝ) / x)⁻¹ : ℝ) : ℂ) ^ verticalLine c t *
            smoothKernel (verticalLine c t) := by
      rw [← MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with t
      rw [smoothTerm_eq_scalar f β x c hx n hn t]
      ring
    rw [heq]
    unfold weightedTerm
    calc
      _ = LSeries.term f (β : ℂ) n *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t : ℝ, ((((n : ℝ) / x)⁻¹ : ℝ) : ℂ) ^ verticalLine c t *
              smoothKernel (verticalLine c t)) := by ring
      _ = _ := by rw [hscalar]

/-- Exact arithmetic smoothed Perron inversion on a line of absolute
convergence. -/
theorem arithmetic_smooth_inversion (f : ℕ → ℂ) (β x c : ℝ)
    (hx : 0 < x) (hc : 1 ≤ c) (hf : LSeriesSummable f ((β + c : ℝ) : ℂ)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, LSeries f ((β : ℂ) + verticalLine c t) *
        ((x : ℂ) ^ verticalLine c t * smoothKernel (verticalLine c t))) =
      weightedSum f β x := by
  have hInt := fun n => smoothTerm_integrable f β x c hx hc n
  have hsum := summable_integral_norm_smoothTerm f β x c hx hc hf
  have hswap := integral_tsum_of_summable_integral_norm hInt hsum
  have heq (t : ℝ) : (∑' n : ℕ, smoothTerm f β x c n t) =
      LSeries f ((β : ℂ) + verticalLine c t) *
        ((x : ℂ) ^ verticalLine c t * smoothKernel (verticalLine c t)) := by
    simp only [smoothTerm, tsum_mul_right, LSeries]
  simp_rw [heq] at hswap
  calc
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∑' n : ℕ, ∫ t : ℝ, smoothTerm f β x c n t) := by rw [hswap]
    _ = ∑' n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, smoothTerm f β x c n t) := by rw [tsum_mul_left]
    _ = ∑' n : ℕ, weightedTerm f β x n := tsum_congr (smoothTerm_integral f β x c hx hc)
    _ = weightedSum f β x := by
      unfold weightedSum
      apply tsum_eq_sum
      intro n hn
      have hn' : ⌊x⌋₊ < n := by
        by_contra h
        apply hn
        exact Finset.mem_range.mpr (by omega)
      exact weightedTerm_eq_zero_of_floor_lt f β x hx n hn'

#print axioms norm_smoothTerm_le
#print axioms summable_integral_norm_smoothTerm
#print axioms smoothTerm_integral
#print axioms arithmetic_smooth_inversion
end GPY.SiegelArithmeticInversion

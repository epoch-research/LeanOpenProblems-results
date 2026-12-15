import Submission.GPY.SiegelKernelInversion

/-!
# Decay of the eighth-order smoothing kernel

The pole product gives ninth-order vertical decay away from its real poles.
The explicit bounds here will be used on the starting and shifted contours;
they are elementary and independent of prime distribution.
-/

open Complex Real Filter Finset Set MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 10000000
namespace GPY.SiegelKernelBounds
open GPY.SiegelSmoothing GPY.ArithmeticPerron

/-- If each linear factor is bounded below, their reciprocal product is
bounded by the corresponding ninth power. -/
theorem norm_smoothKernel_le_of_factors (z : ℂ) (a : ℝ) (ha : 0 < a)
    (h : ∀ j ∈ Finset.range 9, a ≤ ‖z + (j : ℂ)‖) :
    ‖smoothKernel z‖ ≤ a⁻¹ ^ 9 := by
  have hprod : a ^ 9 ≤ ∏ j ∈ Finset.range 9, ‖z + (j : ℂ)‖ := by
    have hh := Finset.prod_le_prod (f := fun _ : ℕ => a)
      (g := fun j : ℕ => ‖z + (j : ℂ)‖) (fun _ _ => ha.le) h
    simpa using hh
  have hprodpos : 0 < ∏ j ∈ Finset.range 9, ‖z + (j : ℂ)‖ :=
    lt_of_lt_of_le (pow_pos ha _) hprod
  rw [smoothKernel, norm_inv, poleProduct, norm_prod]
  rw [inv_pow]
  exact inv_anti₀ (pow_pos ha _) hprod

/-- On a line at real part at least one, all factors dominate
`(1+|t|)/2`. -/
theorem norm_smoothKernel_right (c t : ℝ) (hc : 1 ≤ c) :
    ‖smoothKernel (verticalLine c t)‖ ≤ 2 ^ (9 : ℕ) / (1 + |t|) ^ 9 := by
  let a : ℝ := (1 + |t|) / 2
  have ha : 0 < a := by dsimp [a]; have := abs_nonneg t; positivity
  have hf (j : ℕ) (hj : j ∈ Finset.range 9) : a ≤ ‖verticalLine c t + (j : ℂ)‖ := by
    have hre := Complex.abs_re_le_norm (verticalLine c t + (j : ℂ))
    have him := Complex.abs_im_le_norm (verticalLine c t + (j : ℂ))
    have hvim : (verticalLine c t).im = t := by simp [verticalLine]
    simp only [Complex.add_re, verticalLine_re, Complex.natCast_re] at hre
    simp only [Complex.add_im, hvim, Complex.natCast_im, add_zero] at him
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hre' : 1 ≤ ‖verticalLine c t + (j : ℂ)‖ := by
      calc
        (1 : ℝ) ≤ c + (j : ℝ) := by linarith
        _ ≤ |c + (j : ℝ)| := le_abs_self _
        _ ≤ _ := hre
    dsimp [a]
    linarith
  have h := norm_smoothKernel_le_of_factors (verticalLine c t) a ha hf
  calc
    _ ≤ a⁻¹ ^ 9 := h
    _ = 2 ^ (9 : ℕ) / (1 + |t|) ^ 9 := by
      dsimp [a]
      rw [inv_div, div_pow]

/-- On the shifted line between `-1/4` and `-1/8`, all factors dominate
`(1+|t|)/16`. -/
theorem norm_smoothKernel_left (c t : ℝ) (hclo : -(1 / 4 : ℝ) ≤ c)
    (hchi : c ≤ -(1 / 8 : ℝ)) :
    ‖smoothKernel (verticalLine c t)‖ ≤ 16 ^ (9 : ℕ) / (1 + |t|) ^ 9 := by
  let a : ℝ := (1 + |t|) / 16
  have ha : 0 < a := by dsimp [a]; have := abs_nonneg t; positivity
  have hf (j : ℕ) (hj : j ∈ Finset.range 9) : a ≤ ‖verticalLine c t + (j : ℂ)‖ := by
    have hre := Complex.abs_re_le_norm (verticalLine c t + (j : ℂ))
    have him := Complex.abs_im_le_norm (verticalLine c t + (j : ℂ))
    have hvim : (verticalLine c t).im = t := by simp [verticalLine]
    simp only [Complex.add_re, verticalLine_re, Complex.natCast_re] at hre
    simp only [Complex.add_im, hvim, Complex.natCast_im, add_zero] at him
    have hre' : 1 / 8 ≤ ‖verticalLine c t + (j : ℂ)‖ := by
      by_cases hj0 : j = 0
      · subst j
        simp only [Nat.cast_zero, add_zero] at hre
        have habs : 1 / 8 ≤ |c| := by
          calc
            (1 / 8 : ℝ) ≤ -c := by linarith
            _ ≤ |c| := neg_le_abs c
        simpa using habs.trans hre
      · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        have habs : 1 / 8 ≤ |c + (j : ℝ)| := by
          calc
            (1 / 8 : ℝ) ≤ c + (j : ℝ) := by linarith
            _ ≤ |c + (j : ℝ)| := le_abs_self _
        simpa using habs.trans hre
    dsimp [a]
    have ht := abs_nonneg t
    nlinarith
  have h := norm_smoothKernel_le_of_factors (verticalLine c t) a ha hf
  calc
    _ ≤ a⁻¹ ^ 9 := h
    _ = 16 ^ (9 : ℕ) / (1 + |t|) ^ 9 := by
      dsimp [a]
      rw [inv_div, div_pow]

/-- On a horizontal side of height at least one, every factor dominates
`(1+|t|)/2` regardless of real part. -/
theorem norm_smoothKernel_high (z : ℂ) (ht : 1 ≤ |z.im|) :
    ‖smoothKernel z‖ ≤ 2 ^ (9 : ℕ) / (1 + |z.im|) ^ 9 := by
  let a : ℝ := (1 + |z.im|) / 2
  have ha : 0 < a := by dsimp [a]; have := abs_nonneg z.im; positivity
  have hf (j : ℕ) (hj : j ∈ Finset.range 9) : a ≤ ‖z + (j : ℂ)‖ := by
    have him := Complex.abs_im_le_norm (z + (j : ℂ))
    simp only [Complex.add_im, Complex.natCast_im, add_zero] at him
    dsimp [a]
    linarith
  have h := norm_smoothKernel_le_of_factors z a ha hf
  calc
    _ ≤ a⁻¹ ^ 9 := h
    _ = 2 ^ (9 : ℕ) / (1 + |z.im|) ^ 9 := by
      dsimp [a]
      rw [inv_div, div_pow]

/-- Ninth-order decay is controlled by the integrable Cauchy kernel. -/
theorem inv_one_add_abs_pow_nine_le (t : ℝ) :
    ((1 + |t|) ^ 9)⁻¹ ≤ (1 + t ^ 2)⁻¹ := by
  have hbase : 1 ≤ 1 + |t| := by have := abs_nonneg t; linarith
  have hpow : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 9 :=
    pow_le_pow_right₀ hbase (by norm_num)
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
    nlinarith [sq_abs t, abs_nonneg t]
  exact inv_anti₀ (by positivity : 0 < 1 + t ^ 2) (hsq.trans hpow)

#print axioms norm_smoothKernel_le_of_factors
#print axioms norm_smoothKernel_right
#print axioms norm_smoothKernel_left
#print axioms norm_smoothKernel_high
#print axioms inv_one_add_abs_pow_nine_le
end GPY.SiegelKernelBounds

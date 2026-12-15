import Submission.GPY.SiegelSmoothing
import Submission.GPY.ArithmeticPerron

/-!
# Inverse Perron transform of the positive smoothing kernel

The finite partial-fraction decomposition reduces the kernel to nine scalar
Perron kernels.  Taking the verified finite-height Perron limit gives exactly
`(1-v)^8/8!` on `0 < v ≤ 1` and zero above the support.
-/

open Complex Real Filter Finset Set MeasureTheory intervalIntegral
open scoped Topology BigOperators
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
namespace GPY.SiegelKernelInversion
open GPY.SiegelSmoothing GPY.PerronKernel GPY.ArithmeticPerron

/-- The finite-height inverse transform at the positive argument `v`. -/
noncomputable def smoothInverse (v c H : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t : ℝ in (-H)..H, ((v⁻¹ : ℝ) : ℂ) ^ verticalLine c t *
      smoothKernel (verticalLine c t)

/-- Every shifted factor has positive real part on a positive vertical line. -/
theorem verticalLine_add_nat_ne_zero (c : ℝ) (hc : 0 < c) (t : ℝ) (j : ℕ) :
    verticalLine c t + (j : ℂ) ≠ 0 := by
  apply Complex.ne_zero_of_re_pos
  simp only [Complex.add_re, verticalLine_re, Complex.natCast_re]
  positivity

/-- Moving a shifted linear denominator into a Perron line produces the
factor `v^j`. -/
theorem line_shift_pole_integrand (v c t : ℝ) (hv : 0 < v) (hc : 0 < c) (j : ℕ) :
    ((v⁻¹ : ℝ) : ℂ) ^ verticalLine c t / (verticalLine c t + (j : ℂ)) =
      (v : ℂ) ^ j * perronIntegrand v⁻¹ (c + (j : ℝ)) t := by
  have hv0 : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hu0 : ((v⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hv.ne')
  have hline : verticalLine (c + (j : ℝ)) t = verticalLine c t + (j : ℂ) := by
    simp only [verticalLine, Complex.ofReal_add, Complex.ofReal_natCast]
    ring
  have hpow : ((v⁻¹ : ℝ) : ℂ) ^ verticalLine (c + (j : ℝ)) t =
      ((v⁻¹ : ℝ) : ℂ) ^ verticalLine c t * ((v⁻¹ : ℝ) : ℂ) ^ j := by
    rw [hline, Complex.cpow_add _ _ hu0, Complex.cpow_natCast]
  have hinv : (v : ℂ) ^ j * ((v⁻¹ : ℝ) : ℂ) ^ j = 1 := by
    rw [Complex.ofReal_inv, ← mul_pow, mul_inv_cancel₀ hv0, one_pow]
  unfold perronIntegrand
  change ((v⁻¹ : ℝ) : ℂ) ^ verticalLine c t / (verticalLine c t + (j : ℂ)) =
    (v : ℂ) ^ j * (((v⁻¹ : ℝ) : ℂ) ^ verticalLine (c + (j : ℝ)) t /
      verticalLine (c + (j : ℝ)) t)
  rw [hpow, hline]
  calc
    _ = ((v : ℂ) ^ j * ((v⁻¹ : ℝ) : ℂ) ^ j) *
        (((v⁻¹ : ℝ) : ℂ) ^ verticalLine c t / (verticalLine c t + (j : ℂ))) := by
          rw [hinv, one_mul]
    _ = _ := by ring

/-- Pointwise finite partial fractions along the contour. -/
theorem smooth_integrand_eq_sum (v c t : ℝ) (hv : 0 < v) (hc : 0 < c) :
    ((v⁻¹ : ℝ) : ℂ) ^ verticalLine c t * smoothKernel (verticalLine c t) =
      (40320 : ℂ)⁻¹ *
        ∑ j ∈ Finset.range 9, ((-1 : ℂ) ^ j * (Nat.choose 8 j : ℂ) * (v : ℂ) ^ j) *
          perronIntegrand v⁻¹ (c + (j : ℝ)) t := by
  rw [smoothKernel_partial_fraction _ (fun j hj => verticalLine_add_nat_ne_zero c hc t j)]
  have heq : (∑ j ∈ Finset.range 9,
      ((v⁻¹ : ℝ) : ℂ) ^ verticalLine c t *
        ((-1 : ℂ) ^ j * (Nat.choose 8 j : ℂ) / (verticalLine c t + (j : ℂ)))) =
      ∑ j ∈ Finset.range 9,
        ((-1 : ℂ) ^ j * (Nat.choose 8 j : ℂ) * (v : ℂ) ^ j) *
          perronIntegrand v⁻¹ (c + (j : ℝ)) t := by
    apply Finset.sum_congr rfl
    intro j hj
    calc
      _ = ((-1 : ℂ) ^ j * (Nat.choose 8 j : ℂ)) *
          (((v⁻¹ : ℝ) : ℂ) ^ verticalLine c t / (verticalLine c t + (j : ℂ))) := by ring
      _ = ((-1 : ℂ) ^ j * (Nat.choose 8 j : ℂ)) *
          ((v : ℂ) ^ j * perronIntegrand v⁻¹ (c + (j : ℝ)) t) := by
            rw [line_shift_pole_integrand v c t hv hc j]
      _ = _ := by ring
  rw [← heq, ← Finset.mul_sum]
  ring

/-- Exact finite-height reduction to the nine scalar Perron kernels. -/
theorem smoothInverse_eq_perron (v c H : ℝ) (hv : 0 < v) (hc : 0 < c) :
    smoothInverse v c H = (40320 : ℂ)⁻¹ *
      ∑ j ∈ Finset.range 9, ((-1 : ℂ) ^ j * (Nat.choose 8 j : ℂ) * (v : ℂ) ^ j) *
        truncatedPerronKernel v⁻¹ (c + (j : ℝ)) H := by
  have hint (j : ℕ) : IntervalIntegrable
      (fun t : ℝ => ((-1 : ℂ) ^ j * (Nat.choose 8 j : ℂ) * (v : ℂ) ^ j) *
        perronIntegrand v⁻¹ (c + (j : ℝ)) t) volume (-H) H := by
    have hcj : 0 < c + (j : ℝ) := by positivity
    exact (intervalIntegrable_perronIntegrand (inv_ne_zero hv.ne') hcj.ne' (-H) H).const_mul _
  unfold smoothInverse
  have heq : (∫ t : ℝ in (-H)..H, ((v⁻¹ : ℝ) : ℂ) ^ verticalLine c t *
        smoothKernel (verticalLine c t)) =
      (40320 : ℂ)⁻¹ *
        ∑ j ∈ Finset.range 9, ((-1 : ℂ) ^ j * (Nat.choose 8 j : ℂ) * (v : ℂ) ^ j) *
          (∫ t : ℝ in (-H)..H, perronIntegrand v⁻¹ (c + (j : ℝ)) t) := by
    simp_rw [smooth_integrand_eq_sum v c _ hv hc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum (fun j _ => hint j)]
    simp_rw [intervalIntegral.integral_const_mul]
  rw [heq]
  unfold truncatedPerronKernel
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The finite residue sum is precisely the compactly supported polynomial
weight, including at the cutoff endpoint. -/
theorem residue_sum_eq_weight (v : ℝ) (hv : 0 < v) :
    (40320 : ℂ)⁻¹ *
      ∑ j ∈ Finset.range 9, ((-1 : ℂ) ^ j * (Nat.choose 8 j : ℂ) * (v : ℂ) ^ j) *
        perronStep v⁻¹ = (positiveWeight v : ℂ) := by
  have hsum : (∑ j ∈ Finset.range 9,
      ((-1 : ℂ) ^ j * (Nat.choose 8 j : ℂ) * (v : ℂ) ^ j) * perronStep v⁻¹) =
      (1 - (v : ℂ)) ^ 8 * perronStep v⁻¹ := by
    rw [← Finset.sum_mul, binomial_eight]
  rw [hsum]
  rcases lt_trichotomy v 1 with hlt | heq | hgt
  · have hu : 1 < v⁻¹ := (one_lt_inv₀ hv).2 hlt
    rw [perronStep_of_one_lt hu, mul_one, positiveWeight, if_pos ⟨hv, hlt.le⟩]
    push_cast
    ring
  · subst v
    simp [positiveWeight]
  · have hu : v⁻¹ < 1 := (inv_lt_one₀ hv).2 hgt
    rw [perronStep_of_lt_one hu, mul_zero, mul_zero, positiveWeight, if_neg]
    · simp
    · exact fun h => (not_le_of_gt hgt) h.2

/-- The finite-height inverse kernel converges to the nonnegative polynomial
weight. -/
theorem tendsto_smoothInverse (v c : ℝ) (hv : 0 < v) (hc : 0 < c) :
    Tendsto (smoothInverse v c) atTop (𝓝 (positiveWeight v : ℂ)) := by
  have hsum := tendsto_finset_sum (Finset.range 9) (fun j hj =>
    (tendsto_truncatedPerronKernel (inv_pos.mpr hv) (show 0 < c + (j : ℝ) by positivity)).const_mul
      ((-1 : ℂ) ^ j * (Nat.choose 8 j : ℂ) * (v : ℂ) ^ j))
  have hlim := hsum.const_mul (40320 : ℂ)⁻¹
  rw [residue_sum_eq_weight v hv] at hlim
  exact hlim.congr' (Filter.Eventually.of_forall (fun H => (smoothInverse_eq_perron v c H hv hc).symm))

#print axioms line_shift_pole_integrand
#print axioms smoothInverse_eq_perron
#print axioms residue_sum_eq_weight
#print axioms tendsto_smoothInverse
end GPY.SiegelKernelInversion

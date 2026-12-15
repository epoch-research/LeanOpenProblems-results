import Submission.GPY.CharacterContour

/-!
# The simple pole in finite-height Perron inversion

The contribution of `1/(s-1)` to a finite Perron integral is expressed
exactly as a difference of two verified scalar Perron kernels.  In particular
it equals `x-1` up to an explicit `O(x^c/(H log x))` error.  This is the
residue needed to treat the principal character, without postulating a
residue theorem or a prime number theorem.
-/

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
set_option maxHeartbeats 8000000
namespace GPY.PerronPole
open GPY.ArithmeticPerron GPY.PerronKernel

/-- The finite vertical Perron contribution of a simple pole at `s = 1`. -/
noncomputable def poleIntegral (x c H : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    (∫ t : ℝ in (-H)..H,
      (verticalLine c t - 1)⁻¹ * perronIntegrand x c t)

/-- Partial fractions reduce the pole integrand to two scalar Perron
kernels on lines with real parts `c-1` and `c`. -/
theorem poleIntegrand_eq (x c t : ℝ) (hx : 0 < x) (hc : 1 < c) :
    (verticalLine c t - 1)⁻¹ * perronIntegrand x c t =
      (x : ℂ) * perronIntegrand x (c - 1) t - perronIntegrand x c t := by
  have hline : verticalLine c t - 1 = verticalLine (c - 1) t := by
    simp only [verticalLine, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hline0 : verticalLine c t ≠ 0 := verticalLine_ne_zero (by linarith) t
  have hline1 : verticalLine c t - 1 ≠ 0 := by
    rw [hline]
    exact verticalLine_ne_zero (by linarith) t
  have hpow : (x : ℂ) ^ verticalLine c t =
      (x : ℂ) * (x : ℂ) ^ verticalLine (c - 1) t := by
    have he : verticalLine c t = verticalLine (c - 1) t + 1 := by rw [← hline]; ring
    rw [he, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one]
    ring
  unfold perronIntegrand
  change (verticalLine c t - 1)⁻¹ * ((x : ℂ) ^ verticalLine c t / verticalLine c t) =
    (x : ℂ) * ((x : ℂ) ^ verticalLine (c - 1) t / verticalLine (c - 1) t) -
      (x : ℂ) ^ verticalLine c t / verticalLine c t
  have hpow' : (x : ℂ) ^ verticalLine c t =
      (x : ℂ) * (x : ℂ) ^ (verticalLine c t - 1) := by
    rw [hline]
    exact hpow
  simp_rw [← hline]
  rw [hpow']
  field_simp
  <;> ring

/-- Exact finite-height formula for the simple-pole contribution. -/
theorem poleIntegral_eq_kernels (x c H : ℝ) (hx : 0 < x) (hc : 1 < c) :
    poleIntegral x c H = (x : ℂ) * truncatedPerronKernel x (c - 1) H -
      truncatedPerronKernel x c H := by
  have hI₁ := intervalIntegrable_perronIntegrand hx.ne' (by linarith : c - 1 ≠ 0) (-H) H
  have hI₂ := intervalIntegrable_perronIntegrand hx.ne' (by linarith : c ≠ 0) (-H) H
  unfold poleIntegral truncatedPerronKernel
  have heq : (∫ t : ℝ in (-H)..H,
      (verticalLine c t - 1)⁻¹ * perronIntegrand x c t) =
      ∫ t : ℝ in (-H)..H,
        (x : ℂ) * perronIntegrand x (c - 1) t - perronIntegrand x c t := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact poleIntegrand_eq x c t hx hc
  rw [heq, intervalIntegral.integral_sub (hI₁.const_mul _) hI₂,
    intervalIntegral.integral_const_mul]
  ring

/-- The simple-pole contribution has main term `x-1`, with an explicit
finite-height error. -/
theorem norm_poleIntegral_sub_main_le (x c H : ℝ) (hx : 1 < x) (hc : 1 < c) (hH : 0 < H) :
    ‖poleIntegral x c H - ((x - 1 : ℝ) : ℂ)‖ ≤
      2 * x ^ c / (Real.pi * H * Real.log x) := by
  have hxpos : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  have h₁ := norm_truncatedPerronKernel_sub_one_le_of_one_lt (x := x) (c := c - 1) hx (by linarith) hH
  have h₂ := norm_truncatedPerronKernel_sub_one_le_of_one_lt (x := x) (c := c) hx (by linarith) hH
  rw [abs_of_pos hlog] at h₁ h₂
  rw [poleIntegral_eq_kernels x c H hxpos hc]
  have heq : (x : ℂ) * truncatedPerronKernel x (c - 1) H - truncatedPerronKernel x c H -
      ((x - 1 : ℝ) : ℂ) =
      (x : ℂ) * (truncatedPerronKernel x (c - 1) H - 1) -
        (truncatedPerronKernel x c H - 1) := by push_cast; ring
  rw [heq]
  have hpow : x * x ^ (c - 1) = x ^ c := by
    calc
      _ = x ^ (1 : ℝ) * x ^ (c - 1) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + (c - 1)) := (Real.rpow_add hxpos _ _).symm
      _ = _ := by congr 1; ring
  calc
    _ ≤ ‖(x : ℂ) * (truncatedPerronKernel x (c - 1) H - 1)‖ +
        ‖truncatedPerronKernel x c H - 1‖ := norm_sub_le _ _
    _ ≤ x * (x ^ (c - 1) / (Real.pi * H * Real.log x)) +
        x ^ c / (Real.pi * H * Real.log x) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ hxpos.le) h₂
    _ = _ := by rw [← mul_div_assoc, hpow]; ring

#print axioms poleIntegrand_eq
#print axioms poleIntegral_eq_kernels
#print axioms norm_poleIntegral_sub_main_le
end GPY.PerronPole

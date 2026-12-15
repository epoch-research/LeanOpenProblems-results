import Submission.GPY.SiegelSmoothedNumerator
import Submission.GPY.SiegelKernelBounds

/-!
# Pointwise bounds for the smoothed character contour

The four-factor product grows at most quartically in the height, while the
smoothing kernel has ninth-order decay.  The resulting bound is dominated by
the integrable Cauchy kernel, with an explicit conductor dependence `q^6`.
-/

open Complex Real Filter Finset Set MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 12000000
namespace GPY.SiegelContourPointwise
open GPY.ArithmeticPerron GPY.SiegelTwoPoleContour GPY.SiegelSmoothing
open GPY.SiegelCharacterProduct GPY.SiegelSmoothedNumerator GPY.SiegelKernelBounds

/-- A fixed constant for the crude smoothed contour bounds. -/
noncomputable def contourConstant : ℝ := 3456 * 16 ^ (9 : ℕ)

theorem contourConstant_pos : 0 < contourConstant := by
  norm_num [contourConstant]

/-- The excess ninth-order smoothing dominates the Cauchy kernel. -/
theorem fourth_div_ninth_le_cauchy (t : ℝ) :
    (1 + |t|) ^ 4 / (1 + |t|) ^ 9 ≤ (1 + t ^ 2)⁻¹ := by
  let u : ℝ := 1 + |t|
  have hu : 1 ≤ u := by dsimp [u]; have := abs_nonneg t; linarith
  have hup : 0 < u := by linarith
  have hpow : u ^ 2 ≤ u ^ 5 := pow_le_pow_right₀ hu (by norm_num)
  have hsq : 1 + t ^ 2 ≤ u ^ 2 := by dsimp [u]; nlinarith [sq_abs t, abs_nonneg t]
  have heq : u ^ 4 / u ^ 9 = (u ^ 5)⁻¹ := by
    have he : u ^ 9 = u ^ 4 * u ^ 5 := by ring
    rw [he]
    field_simp
  change u ^ 4 / u ^ 9 ≤ _
  rw [heq]
  exact inv_anti₀ (by positivity : 0 < 1 + t ^ 2) (hsq.trans hpow)

/-- The Cauchy majorant is at most reciprocal height away from zero. -/
theorem cauchy_le_inv_abs (t : ℝ) (ht : 0 < |t|) :
    (1 + t ^ 2)⁻¹ ≤ |t|⁻¹ := by
  have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
  have habs : 0 ≤ |t| := abs_nonneg t
  have hden : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1 / 2)]
  exact inv_anti₀ ht hden

/-- A pointwise bound whenever the kernel has its ninth-order bound and the
zeta argument stays a fixed distance from its pole. -/
theorem norm_twoPole_le_cauchy {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (hχ : ∀ i, χ i ≠ 1) (hm : m ≤ 3)
    (β x : ℝ) (hx : 0 < x) (z : ℂ)
    (hzdom : z ∈ contourDomain) (hz : z ≠ 0) (hzα : z ≠ ((1 - β : ℝ) : ℂ))
    (hslo : 3 / 4 ≤ ((β : ℂ) + z).re) (hshi : ((β : ℂ) + z).re ≤ 2)
    (hpole : (1 / 4 : ℝ) ≤ ‖(β : ℂ) + z - 1‖)
    (hkernel : ‖smoothKernel z‖ ≤ 16 ^ (9 : ℕ) / (1 + |z.im|) ^ 9) :
    ‖twoPoleIntegrand (smoothedNumerator χ β x) (1 - β) z‖ ≤
      contourConstant * (q : ℝ) ^ 6 * x ^ z.re * (1 + z.im ^ 2)⁻¹ := by
  let u : ℝ := 1 + |z.im|
  have hu : 0 < u := by dsimp [u]; have := abs_nonneg z.im; positivity
  have hp := norm_zeta_characterProduct_le χ hχ hm ((β : ℂ) + z) hslo hshi hpole
  have hp' : ‖riemannZeta ((β : ℂ) + z) * characterProduct χ ((β : ℂ) + z)‖ ≤
      3456 * (q : ℝ) ^ 6 * u ^ 4 := by
    simpa [u] using hp
  have hxpow : 0 ≤ x ^ z.re := Real.rpow_nonneg hx.le _
  have hc : 0 ≤ 3456 * (q : ℝ) ^ 6 * x ^ z.re * 16 ^ (9 : ℕ) := by positivity
  rw [twoPole_eq_smoothed_product χ β x z hzdom hz hzα, norm_mul,
    norm_mul ((x : ℂ) ^ z) (smoothKernel z), Complex.norm_cpow_eq_rpow_re_of_pos hx]
  calc
    _ ≤ (3456 * (q : ℝ) ^ 6 * u ^ 4) *
        (x ^ z.re * (16 ^ (9 : ℕ) / u ^ 9)) := by
          apply mul_le_mul hp'
          · exact mul_le_mul_of_nonneg_left hkernel hxpow
          · positivity
          · positivity
    _ = (3456 * (q : ℝ) ^ 6 * x ^ z.re * 16 ^ (9 : ℕ)) * (u ^ 4 / u ^ 9) := by ring
    _ ≤ (3456 * (q : ℝ) ^ 6 * x ^ z.re * 16 ^ (9 : ℕ)) * (1 + z.im ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (fourth_div_ninth_le_cauchy z.im) hc
    _ = _ := by dsimp [contourConstant]; ring

#print axioms contourConstant_pos
#print axioms fourth_div_ninth_le_cauchy
#print axioms cauchy_le_inv_abs
#print axioms norm_twoPole_le_cauchy
end GPY.SiegelContourPointwise

import Submission.GPY.ZetaZeroFree
import Submission.GPY.PrincipalContour

/-!
# Quantitative logarithmic-derivative bound in the zeta zero-free strip

The unconditional logarithmic-power lower bound for zeta, together with the
Cauchy derivative bound, controls the logarithmic derivative.  We also transfer
it to the entire pole-removed function used by the Perron contour argument.
The estimates in this file apply away from the real axis.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 10000000
namespace GPY.ZetaLogDerivative
open GPY.ZetaZeroFree GPY.ZetaZeroFreeConstants GPY.ZetaDerivativeBound
open GPY.ZetaHorizontal GPY.ScaleBounds GPY.PrincipalContour

/-- Away from the pole, the conductor-one pole-removed L-function is
`(s-1) ζ(s)`. -/
theorem zetaRegularized_eq_mul (s : ℂ) (hs : s ≠ 1) :
    zetaRegularized s = (s - 1) * riemannZeta s := by
  simp [zetaRegularized, DirichletCharacter.LFunctionTrivChar₁,
    Function.update_of_ne hs, DirichletCharacter.LFunctionTrivChar]

/-- Derivative of the pole-removed conductor-one function away from the pole. -/
theorem deriv_zetaRegularized_eq (s : ℂ) (hs : s ≠ 1) :
    deriv zetaRegularized s = (s - 1) * deriv riemannZeta s + riemannZeta s := by
  have h := DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs
  simpa [zetaRegularized, DirichletCharacter.LFunctionTrivChar] using h

/-- Exact logarithmic-derivative decomposition away from the pole and zeros. -/
theorem zetaRegularizedLogDeriv_eq (s : ℂ) (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    zetaRegularizedLogDeriv s = -(s - 1)⁻¹ - deriv riemannZeta s / riemannZeta s := by
  unfold zetaRegularizedLogDeriv
  rw [deriv_zetaRegularized_eq s hs, zetaRegularized_eq_mul s hs]
  have hs0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp
  <;> ring

/-- In the quantitative zeta strip at nonzero height, the pole-removed zeta
function is nonzero and its logarithmic derivative grows at most like the
ninth power of the logarithmic height. -/
theorem regularized_logderiv_bound_in_strip (A : ℝ) (hA : 1 < A)
    (hreal : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖riemannZeta (1 + (x : ℂ))‖ ≤ A / x)
    (M : ℕ) (hM : 1 ≤ M) (s : ℂ)
    (hslo : 1 - zetaWidth A (logScale (M + 1)) ≤ s.re)
    (hshi : s.re ≤ 3 / 2) (htlo : 2 ≤ |s.im|)
    (hthi : 2 * |s.im| ≤ (M : ℝ) - 1) :
    zetaRegularized s ≠ 0 ∧
      ‖zetaRegularizedLogDeriv s‖ ≤
        (1 + 2 * zetaD * zetaK A) * logScale (M + 1) ^ 9 := by
  let L := logScale (M + 1)
  let d := zetaWidth A L
  have hA0 : 0 ≤ A := by linarith
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have hd : 0 < d := zetaWidth_pos A L hA0 hL
  have hdq : d ≤ 1 / (4 * L) := zetaWidth_le_quarter_log A L hA0 hL
  have hlow : d * L ^ 2 < ‖riemannZeta s‖ :=
    zeta_lower_in_log_power_strip A hA hreal M hM s hslo hshi htlo hthi
  have hden0 : 0 < d * L ^ 2 := by positivity
  have hzpos : 0 < ‖riemannZeta s‖ := hden0.trans hlow
  have hz : riemannZeta s ≠ 0 := norm_pos_iff.mp hzpos
  have hs1 : s ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    simp only [one_im] at hi
    rw [hi, abs_zero] at htlo
    norm_num at htlo
  have hreg : zetaRegularized s ≠ 0 := by
    rw [zetaRegularized_eq_mul s hs1]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) hz
  constructor
  · exact hreg
  · have hderiv : ‖deriv riemannZeta s‖ ≤ zetaD * L ^ 2 := by
      apply norm_deriv_zeta_le_logScale_sq M hM
      · change 1 - 1 / (4 * L) ≤ s.re
        linarith
      · exact hshi
      · exact htlo
      · have ht0 := abs_nonneg s.im
        linarith
    have hpole : ‖(s - 1)⁻¹‖ ≤ 1 := by
      have him := Complex.abs_im_le_norm (s - 1)
      have him' : |s.im| ≤ ‖s - 1‖ := by simpa using him
      have hden : 1 ≤ ‖s - 1‖ := by linarith
      rw [norm_inv]
      exact (inv_le_one₀ (by linarith : 0 < ‖s - 1‖)).2 hden
    have hden : 0 < d * L ^ 2 := by positivity
    have hquot : ‖deriv riemannZeta s / riemannZeta s‖ ≤ zetaD / d := by
      rw [norm_div]
      calc
        _ ≤ (zetaD * L ^ 2) / ‖riemannZeta s‖ :=
          div_le_div_of_nonneg_right hderiv hzpos.le
        _ ≤ (zetaD * L ^ 2) / (d * L ^ 2) :=
          div_le_div_of_nonneg_left (by have := zetaD_pos; positivity) hden hlow.le
        _ = zetaD / d := by field_simp
    have hd_inv : zetaD / d = 2 * zetaD * zetaK A * L ^ 9 := by
      dsimp [d, zetaWidth]
      field_simp
    have hL9 : 1 ≤ L ^ 9 := one_le_pow₀ hL
    have hbound := (norm_sub_le (-(s - 1)⁻¹) (deriv riemannZeta s / riemannZeta s))
    rw [norm_neg] at hbound
    rw [zetaRegularizedLogDeriv_eq s hs1 hz]
    have h := mul_le_mul_of_nonneg_left hL9 (show (0 : ℝ) ≤ 1 by norm_num)
    rw [hd_inv] at hquot
    nlinarith

#print axioms zetaRegularized_eq_mul
#print axioms deriv_zetaRegularized_eq
#print axioms zetaRegularizedLogDeriv_eq
#print axioms regularized_logderiv_bound_in_strip
end GPY.ZetaLogDerivative

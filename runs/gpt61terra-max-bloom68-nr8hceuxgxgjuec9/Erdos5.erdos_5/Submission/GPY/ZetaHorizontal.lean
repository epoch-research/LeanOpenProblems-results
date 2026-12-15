import Submission.GPY.ZetaThreeFourOne
import Submission.GPY.ArithmeticPerron
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Horizontal variation of zeta near the 1-line

A Cauchy estimate controls `ζ'` uniformly on a logarithmically narrow strip.
The real mean-value theorem transfers this to horizontal variation, a useful
ingredient in the elementary 3-4-1 zero-free argument.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 8000000
namespace GPY.ZetaHorizontal
open GPY.ZetaDerivativeBound GPY.ScaleBounds GPY.ArithmeticPerron

/-- Imaginary part of the vertical-line parametrization. -/
theorem verticalLine_im (u t : ℝ) : (verticalLine u t).im = t := by simp [verticalLine]

/-- Horizontal motion inside the narrow strip changes zeta by at most a
quadratic-logarithmic Lipschitz factor times the distance. -/
theorem norm_zeta_horizontal_sub_le (M : ℕ) (hM : 1 ≤ M) (t a b : ℝ)
    (htlo : 2 ≤ |t|) (hthi : 2 * |t| ≤ (M : ℝ) - 1)
    (hab : a ≤ b) (ha : 1 - 1 / (4 * logScale (M + 1)) ≤ a) (hb : b ≤ 3 / 2) :
    ‖riemannZeta (verticalLine b t) - riemannZeta (verticalLine a t)‖ ≤
      (32 * Real.exp 1 * logScale (M + 1) ^ 2) * (b - a) := by
  have htbound : |t| ≤ (M : ℝ) - 1 := by have := abs_nonneg t; linarith
  have hd : ∀ u ∈ Set.Icc a b,
      HasDerivWithinAt (fun u : ℝ => riemannZeta (verticalLine u t))
        (deriv riemannZeta (verticalLine u t)) (Set.Icc a b) u := by
    intro u hu
    have hne : verticalLine u t ≠ 1 := by
      intro he
      have hi := congrArg Complex.im he
      simp only [verticalLine_im, one_im] at hi
      rw [hi, abs_zero] at htlo
      norm_num at htlo
    have hcomp : HasDerivAt
        (fun z : ℂ => riemannZeta (z + (t : ℂ) * Complex.I))
        (deriv riemannZeta (verticalLine u t)) (u : ℂ) := by
      have hcomp0 := (differentiableAt_riemannZeta hne).hasDerivAt.comp (u : ℂ)
        ((hasDerivAt_id (u : ℂ)).add_const ((t : ℂ) * Complex.I))
      simpa only [mul_one, id_eq, verticalLine, Function.comp_def] using hcomp0
    simpa only [verticalLine] using hcomp.comp_ofReal.hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Ico a b,
      ‖deriv riemannZeta (verticalLine u t)‖ ≤
        32 * Real.exp 1 * logScale (M + 1) ^ 2 := by
    intro u hu
    apply norm_deriv_zeta_le_logScale_sq M hM
    · simpa only [verticalLine_re] using le_trans ha hu.1
    · simpa only [verticalLine_re] using le_trans hu.2.le hb
    · simpa only [verticalLine_im] using htlo
    · simpa only [verticalLine_im] using htbound
  exact norm_image_sub_le_of_norm_deriv_le_segment' hd hbound b ⟨hab, le_rfl⟩

#print axioms verticalLine_im
#print axioms norm_zeta_horizontal_sub_le
end GPY.ZetaHorizontal

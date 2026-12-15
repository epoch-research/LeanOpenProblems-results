import Submission.GPY.CharacterThreeFourOne
import Submission.GPY.ZetaHorizontal

/-!
# Horizontal variation of nonprincipal Dirichlet L-functions

The uniform Cauchy derivative estimate implies a horizontal Lipschitz bound
in the logarithmic strip, uniformly in the modulus and character.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 8000000
namespace GPY.CharacterLHorizontal
open GPY.CharacterLDerivativeBound GPY.ZetaZeroFreeConstants GPY.ZetaHorizontal
open GPY.ScaleBounds GPY.ArithmeticPerron

/-- Horizontal variation inside the narrow strip for a nonprincipal
character, valid at every imaginary height. -/
theorem norm_LFunction_horizontal_sub_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M : ℕ) (hM : 1 ≤ M) (t a b : ℝ)
    (hcut : (q : ℝ) ^ 2 * (3 + |t|) ≤ (M : ℝ))
    (hab : a ≤ b) (ha : 1 - 1 / (4 * logScale (M + 1)) ≤ a) (hb : b ≤ 3 / 2) :
    ‖DirichletCharacter.LFunction χ (verticalLine b t) -
      DirichletCharacter.LFunction χ (verticalLine a t)‖ ≤
      (zetaD * logScale (M + 1) ^ 2) * (b - a) := by
  have hd : ∀ u ∈ Set.Icc a b,
      HasDerivWithinAt (fun u : ℝ => DirichletCharacter.LFunction χ (verticalLine u t))
        (deriv (DirichletCharacter.LFunction χ) (verticalLine u t)) (Set.Icc a b) u := by
    intro u hu
    have hcomp : HasDerivAt
        (fun z : ℂ => DirichletCharacter.LFunction χ (z + (t : ℂ) * Complex.I))
        (deriv (DirichletCharacter.LFunction χ) (verticalLine u t)) (u : ℂ) := by
      have hcomp0 := ((DirichletCharacter.differentiable_LFunction hχ).differentiableAt.hasDerivAt).comp
        (u : ℂ) ((hasDerivAt_id (u : ℂ)).add_const ((t : ℂ) * Complex.I))
      simpa only [mul_one, id_eq, verticalLine, Function.comp_def] using hcomp0
    simpa only [verticalLine] using hcomp.comp_ofReal.hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Ico a b,
      ‖deriv (DirichletCharacter.LFunction χ) (verticalLine u t)‖ ≤
        zetaD * logScale (M + 1) ^ 2 := by
    intro u hu
    apply norm_deriv_LFunction_le_logScale_sq χ hχ M hM
    · simpa only [verticalLine_re] using le_trans ha hu.1
    · simpa only [verticalLine_re] using le_trans hu.2.le hb
    · simpa only [verticalLine_im] using hcut
  exact norm_image_sub_le_of_norm_deriv_le_segment' hd hbound b ⟨hab, le_rfl⟩

#print axioms norm_LFunction_horizontal_sub_le
end GPY.CharacterLHorizontal

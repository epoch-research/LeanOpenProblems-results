import Submission.GPY.CharacterLVerticalBound
import Submission.GPY.ZetaZeroFreeConstants
import Mathlib.Analysis.Complex.Liouville

/-!
# Uniform Cauchy derivative bound for nonprincipal L-functions

The elementary logarithmic bound for `L(s,χ)` on a small circle gives a
quadratic-logarithmic bound for its derivative.  Unlike the zeta version, the
character L-function is entire, so there is no restriction on the imaginary
part.  No zero-free region is used.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 8000000
namespace GPY.CharacterLDerivativeBound
open GPY.CharacterLVerticalBound GPY.ZetaZeroFreeConstants GPY.ScaleBounds

/-- A Cauchy derivative bound uniform in the modulus and nonprincipal
character, at all heights. -/
theorem norm_deriv_LFunction_le_logScale_sq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M : ℕ) (hM : 1 ≤ M) (s : ℂ)
    (hslo : 1 - 1 / (4 * logScale (M + 1)) ≤ s.re)
    (hshi : s.re ≤ 3 / 2)
    (hcut : (q : ℝ) ^ 2 * (3 + |s.im|) ≤ (M : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) s‖ ≤
      zetaD * logScale (M + 1) ^ 2 := by
  let L := logScale (M + 1)
  let r := 1 / (4 * L)
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hrq : r ≤ 1 / 4 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity : 0 < 4 * L)).2
    linarith
  have hR : 1 / (2 * L) = 2 * r := by dsimp [r]; ring
  change 1 - r ≤ s.re at hslo
  have hcircle : ∀ w ∈ Metric.sphere s r,
      ‖DirichletCharacter.LFunction χ w‖ ≤ zetaB * L := by
    intro w hw
    have hw' : ‖w - s‖ ≤ r := by
      have := Metric.sphere_subset_closedBall hw
      simpa only [Metric.mem_closedBall, dist_eq_norm] using this
    have hre := Complex.abs_re_le_norm (w - s)
    have him := Complex.abs_im_le_norm (w - s)
    simp only [sub_re] at hre
    simp only [sub_im] at him
    have hre' := abs_le.mp (hre.trans hw')
    have him' : |w.im - s.im| ≤ r := him.trans hw'
    have hwa : |w.im| ≤ |s.im| + r := by
      have h := abs_sub_abs_le_abs_sub w.im s.im
      linarith
    have hwlo : 1 - 1 / (2 * L) ≤ w.re := by rw [hR]; linarith [hre'.1]
    have hwhi : w.re ≤ 2 := by linarith [hre'.2]
    have hwcut : (q : ℝ) ^ 2 * (2 + |w.im|) ≤ (M : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (show 2 + |w.im| ≤ 3 + |s.im| by linarith) (sq_nonneg (q : ℝ))
      linarith
    have hbound := norm_LFunction_le_logScale χ hχ M hM w hwlo hwhi hwcut
    dsimp [zetaB]
    have h := mul_nonneg (Real.exp_pos (1 : ℝ)).le hLp.le
    linarith
  have hd : DiffContOnCl ℂ (DirichletCharacter.LFunction χ) (Metric.ball s r) :=
    (DirichletCharacter.differentiable_LFunction hχ).diffContOnCl
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd hcircle
  calc
    _ ≤ (zetaB * L) / r := h
    _ = _ := by dsimp [zetaB, zetaD, r, L]; field_simp; ring

#print axioms norm_deriv_LFunction_le_logScale_sq
end GPY.CharacterLDerivativeBound

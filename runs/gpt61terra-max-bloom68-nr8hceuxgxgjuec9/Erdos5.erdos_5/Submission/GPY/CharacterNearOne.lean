import Submission.GPY.RealCharacterStripConstants
import Submission.GPY.CharacterLHorizontal

/-!
# Variation of a nonprincipal L-function near 1

A uniform Cauchy derivative bound gives a Lipschitz estimate along the complex
segment joining `1` to `s`.  This supplies the small-height part of a
zero-free strip once a positive lower bound for `‖L(1,χ)‖` is available.
No uniform lower bound is asserted here.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 12000000
namespace GPY.CharacterNearOne
open GPY.CharacterLDerivativeBound GPY.ZetaZeroFreeConstants GPY.ZetaVerticalBound
open GPY.RealCharacterStripConstants GPY.ScaleBounds

/-- The derivative bound integrated along the segment from `1` to `s`. -/
theorem norm_LFunction_sub_one_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M : ℕ) (hM : 1 ≤ M) (s : ℂ)
    (hslo : 1 - 1 / (4 * logScale (M + 1)) ≤ s.re) (hshi : s.re ≤ 3 / 2)
    (hcut : (q : ℝ) ^ 2 * (3 + |s.im|) ≤ (M : ℝ)) :
    ‖DirichletCharacter.LFunction χ s - DirichletCharacter.LFunction χ 1‖ ≤
      (zetaD * logScale (M + 1) ^ 2) * ‖s - 1‖ := by
  let w : ℝ → ℂ := fun u => 1 + (u : ℂ) * (s - 1)
  have hL : 1 ≤ logScale (M + 1) := logScale_ge_one (M + 1)
  have hL0 : 0 < logScale (M + 1) := by linarith
  have hwre (u : ℝ) : (w u).re = 1 + u * (s.re - 1) := by
    simp [w, Complex.mul_re]
  have hwim (u : ℝ) : (w u).im = u * s.im := by
    simp [w, Complex.mul_im]
  have hd : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ => DirichletCharacter.LFunction χ (w u))
        (deriv (DirichletCharacter.LFunction χ) (w u) * (s - 1)) (Set.Icc (0 : ℝ) 1) u := by
    intro u hu
    have hwder : HasDerivAt (fun z : ℂ => 1 + z * (s - 1)) (s - 1) (u : ℂ) := by
      simpa using ((hasDerivAt_id (u : ℂ)).mul_const (s - 1)).const_add 1
    have hcomp := ((DirichletCharacter.differentiable_LFunction hχ).differentiableAt.hasDerivAt).comp
      (u : ℂ) hwder
    simpa only [w, Function.comp_def] using hcomp.comp_ofReal.hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      ‖deriv (DirichletCharacter.LFunction χ) (w u) * (s - 1)‖ ≤
        (zetaD * logScale (M + 1) ^ 2) * ‖s - 1‖ := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u ≤ 1 := hu.2.le
    have hrelo : 1 - 1 / (4 * logScale (M + 1)) ≤ (w u).re := by
      rw [hwre]
      have hinv : 0 ≤ 1 / (4 * logScale (M + 1)) := by positivity
      nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hslo),
        mul_nonneg (sub_nonneg.mpr hu1) hinv]
    have hrehi : (w u).re ≤ 3 / 2 := by
      rw [hwre]
      nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hshi)]
    have him : |(w u).im| ≤ |s.im| := by
      rw [hwim, abs_mul, abs_of_nonneg hu0]
      exact (mul_le_mul_of_nonneg_right hu1 (abs_nonneg s.im)).trans_eq (one_mul _)
    have hcut' : (q : ℝ) ^ 2 * (3 + |(w u).im|) ≤ (M : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (show 3 + |(w u).im| ≤ 3 + |s.im| by linarith)
        (sq_nonneg (q : ℝ))
      linarith
    have hderiv := norm_deriv_LFunction_le_logScale_sq χ hχ M hM (w u) hrelo hrehi hcut'
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hderiv (norm_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hbound 1
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  simpa only [w, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, one_mul,
    add_sub_cancel, sub_zero, mul_one] using h

/-- A lower bound at `1` persists in the small rectangle determined by
`smallHeight`. -/
theorem LFunction_lower_near_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M : ℕ) (hM : 1 ≤ M)
    (lval : ℝ) (hlval : 0 < lval) (hlval1 : lval ≤ 1)
    (hvalue : lval ≤ ‖DirichletCharacter.LFunction χ 1‖) (s : ℂ)
    (hre : |s.re - 1| ≤ smallHeight (logScale (M + 1)) lval)
    (him : |s.im| ≤ smallHeight (logScale (M + 1)) lval)
    (hcut : (q : ℝ) ^ 2 * (3 + |s.im|) ≤ (M : ℝ)) :
    3 * lval / 4 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  let L := logScale (M + 1)
  let τ := smallHeight L lval
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have ht : 0 < τ := smallHeight_pos L lval hL hlval
  have htq : τ ≤ 1 / (4 * L) := smallHeight_le_quarter_log L lval hL hlval hlval1
  have hinv : 1 / (4 * L) ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * L)).2
    linarith
  have hre' := abs_le.mp hre
  have hslo : 1 - 1 / (4 * L) ≤ s.re := by linarith
  have hshi : s.re ≤ 3 / 2 := by linarith
  have hdist : ‖s - 1‖ ≤ 2 * τ := by
    have h := norm_le_re_im (s - 1)
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h
    linarith
  have hdiff := norm_LFunction_sub_one_le χ hχ M hM s hslo hshi hcut
  have hdiff' : ‖DirichletCharacter.LFunction χ s - DirichletCharacter.LFunction χ 1‖ ≤ lval / 4 := by
    calc
      _ ≤ (zetaD * L ^ 2) * ‖s - 1‖ := hdiff
      _ ≤ (zetaD * L ^ 2) * (2 * τ) :=
        mul_le_mul_of_nonneg_left hdist (by have := zetaD_pos; positivity)
      _ ≤ lval / 4 := smallHeight_deriv_le L lval hL hlval
  have htri := norm_add_le
    (DirichletCharacter.LFunction χ 1 - DirichletCharacter.LFunction χ s)
    (DirichletCharacter.LFunction χ s)
  simp only [sub_add_cancel] at htri
  rw [norm_sub_rev] at htri
  linarith

#print axioms norm_LFunction_sub_one_le
#print axioms LFunction_lower_near_one
end GPY.CharacterNearOne

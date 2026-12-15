import Submission.GPY.ZetaDerivativeBound
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The 3-4-1 inequality for the Riemann zeta function

This specializes Mathlib's Euler-product inequality to the unique character
of conductor one and records a uniform real-axis pole bound in norm.  Both
facts are unconditional and do not use a zero-free region.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 8000000
namespace GPY.ZetaThreeFourOne
open GPY.PrimeReciprocal

/-- Classical Euler-product `3-4-1` inequality, including height zero. -/
theorem zeta_three_four_one (x : ℝ) (hx : 0 < x) (t : ℝ) :
    1 ≤ ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 *
      ‖riemannZeta (1 + (x : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 *
      ‖riemannZeta (1 + (x : ℂ) + 2 * Complex.I * (t : ℂ))‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one
    (1 : DirichletCharacter ℂ 1) hx t
  simpa only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
    norm_mul, norm_pow] using h

/-- Zeta on the real axis is real, in Mathlib's normalization. -/
theorem im_zeta_ofReal (x : ℝ) : (riemannZeta (x : ℂ)).im = 0 := by
  have h := riemannZeta_conj (x : ℂ)
  simp only [Complex.conj_ofReal] at h
  have hi := congrArg Complex.im h
  simp only [Complex.conj_im] at hi
  linarith

/-- Uniform real-axis pole estimate in norm. -/
theorem exists_zeta_real_norm_bound :
    ∃ A : ℝ, 1 < A ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
      ‖riemannZeta (1 + (x : ℂ))‖ ≤ A / x := by
  obtain ⟨A, hA, hζ⟩ := zeta_real_pole_upper
  refine ⟨A, hA, ?_⟩
  intro x hx hx1
  have hp : 0 < (riemannZeta (((1 + x : ℝ) : ℂ))).re :=
    riemannZeta_re_pos_of_one_lt (by linarith)
  have hi := im_zeta_ofReal (1 + x)
  have hn : ‖riemannZeta (((1 + x : ℝ) : ℂ))‖ =
      (riemannZeta (((1 + x : ℝ) : ℂ))).re := by
    rw [← (Complex.abs_re_eq_norm.mpr hi), abs_of_pos hp]
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, hn]
  exact hζ x hx hx1

#print axioms zeta_three_four_one
#print axioms im_zeta_ofReal
#print axioms exists_zeta_real_norm_bound
end GPY.ZetaThreeFourOne

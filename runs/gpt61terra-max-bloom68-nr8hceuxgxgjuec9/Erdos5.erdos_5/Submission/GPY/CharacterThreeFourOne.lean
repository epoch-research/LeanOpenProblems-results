import Submission.GPY.CharacterLDerivativeBound
import Submission.GPY.ZetaThreeFourOne

/-!
# Uniform 3-4-1 ingredients for Dirichlet characters

On the real line to the right of one, every character L-function is bounded
in norm by the Riemann zeta function.  Together with Mathlib's Euler-product
3-4-1 inequality this gives a uniform starting point for excluding zeros of
characters whose square is nonprincipal.
-/

open Complex Real Set Filter Finset
open scoped Topology BigOperators
set_option maxHeartbeats 10000000
namespace GPY.CharacterThreeFourOne
open GPY.PerronZetaBound GPY.ZetaThreeFourOne

/-- On the real half-line of absolute convergence, a character L-function
is bounded by the zeta Dirichlet series. -/
theorem norm_LFunction_real_le_zeta {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℝ) (hx : 0 < x) :
    ‖DirichletCharacter.LFunction χ (1 + (x : ℂ))‖ ≤
      (riemannZeta (((1 + x : ℝ) : ℂ))).re := by
  let z : ℂ := 1 + (x : ℂ)
  have hz : 1 < z.re := by dsimp [z]; simp; linarith
  have hS := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz
  have hp : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + x))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hpoint (n : ℕ) : ‖LSeries.term (fun n : ℕ => χ (n : ZMod q)) z n‖ ≤
      ((n : ℝ) ^ (1 + x))⁻¹ := by
    by_cases hn : n = 0
    · subst n
      simp [LSeries.term_zero, Real.zero_rpow (show (1 : ℝ) + x ≠ 0 by linarith)]
    · rw [LSeries.norm_term_eq, if_neg hn]
      have hre : z.re = 1 + x := by simp [z]
      rw [hre]
      calc
        _ ≤ 1 / (n : ℝ) ^ (1 + x) :=
          div_le_div_of_nonneg_right (χ.norm_le_one _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = _ := by ring
  have hsum : (∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ (n : ZMod q)) z n‖) ≤
      ∑' n : ℕ, ((n : ℝ) ^ (1 + x))⁻¹ :=
    Summable.tsum_le_tsum hpoint hS.norm hp
  rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
  calc
    ‖LSeries (fun n : ℕ => χ (n : ZMod q)) z‖ ≤
        ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ (n : ZMod q)) z n‖ :=
          norm_tsum_le_tsum_norm hS.norm
    _ ≤ ∑' n : ℕ, ((n : ℝ) ^ (1 + x))⁻¹ := hsum
    _ = _ := (real_zeta_eq_pseries (1 + x) (by linarith)).symm

/-- The same real-axis pole constant works uniformly for all moduli and
characters. -/
theorem norm_LFunction_real_le_pole {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (A x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hreal : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖riemannZeta (1 + (x : ℂ))‖ ≤ A / x) :
    ‖DirichletCharacter.LFunction χ (1 + (x : ℂ))‖ ≤ A / x := by
  calc
    _ ≤ (riemannZeta (((1 + x : ℝ) : ℂ))).re := norm_LFunction_real_le_zeta χ x hx
    _ ≤ ‖riemannZeta (((1 + x : ℝ) : ℂ))‖ := Complex.re_le_norm _
    _ ≤ A / x := by simpa only [Complex.ofReal_add, Complex.ofReal_one] using hreal x hx hx1

/-- Norm form of the character 3-4-1 product inequality. -/
theorem character_three_four_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ℝ) (hx : 0 < x) (t : ℝ) :
    1 ≤ ‖DirichletCharacter.LFunctionTrivChar q (1 + (x : ℂ))‖ ^ 3 *
      ‖DirichletCharacter.LFunction χ (1 + (x : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 *
      ‖DirichletCharacter.LFunction (χ ^ 2) (1 + (x : ℂ) + 2 * Complex.I * (t : ℂ))‖ := by
  simpa only [norm_mul, norm_pow] using χ.norm_LFunction_product_ge_one hx t

#print axioms norm_LFunction_real_le_zeta
#print axioms norm_LFunction_real_le_pole
#print axioms character_three_four_one
end GPY.CharacterThreeFourOne

import Submission.GPY.ZetaVerticalBound
import Submission.GPY.ZetaZeroFreeConstants
import Submission.GPY.TotientHarmonic

/-!
# Principal-character L-functions away from the pole

The principal L-function is zeta times a finite Euler product.  On the
half-plane of absolute convergence that product has norm at most
`∏_{p | q} (1 + 1/p)`, which is bounded by the `q`th harmonic number.
This gives an elementary bound uniform in the modulus and is useful for
applying the 3-4-1 inequality also to quadratic characters at nonzero height.
No zero-free or Siegel--Walfisz estimate is assumed.
-/

open Complex Real Set Filter Finset
open scoped Topology BigOperators
set_option maxHeartbeats 10000000
namespace GPY.PrincipalVerticalBound
open GPY.ZetaVerticalBound GPY.ZetaZeroFreeConstants GPY.ScaleBounds GPY.TotientHarmonic

/-- A single Euler factor of a principal character is bounded by `1 + 1/p`
in the half-plane `Re s ≥ 1`. -/
theorem norm_principal_factor_le (p : ℕ) (hp : p.Prime) (s : ℂ)
    (hs : 1 ≤ s.re) :
    ‖1 - (p : ℂ) ^ (-s)‖ ≤ 1 + (p : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpow : ‖(p : ℂ) ^ (-s)‖ ≤ (p : ℝ)⁻¹ := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0, neg_re]
    calc
      _ ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      _ = _ := Real.rpow_neg_one _
  exact (norm_sub_le 1 ((p : ℂ) ^ (-s))).trans (by simpa using add_le_add_left hpow 1)

/-- The whole principal Euler factor costs at most one logarithmic scale. -/
theorem norm_principal_euler_factor_le (q M : ℕ) (hq : 0 < q)
    (hqM : q ≤ M + 1) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ logScale (M + 1) := by
  have hprod : (∏ p ∈ q.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖) ≤
      ∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹) := by
    apply Finset.prod_le_prod
    · intro p hp
      exact norm_nonneg _
    · intro p hp
      exact norm_principal_factor_le p (Nat.prime_of_mem_primeFactors hp) s hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog : Real.log (q : ℝ) ≤ Real.log (((M + 1 : ℕ) : ℝ)) :=
    Real.log_le_log hq0 (by exact_mod_cast hqM)
  rw [norm_prod]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹) := hprod
    _ ≤ (harmonic q : ℝ) := prime_product_le_harmonic q hq
    _ ≤ 1 + Real.log (q : ℝ) := harmonic_le_one_add_log q
    _ ≤ logScale (M + 1) := by dsimp [logScale]; linarith

/-- Uniform principal-character bound to the right of the 1-line at height
at least one. -/
theorem norm_principal_LFunction_le_logScale_sq (q M : ℕ) [NeZero q]
    (hM : 1 ≤ M) (hqM : q ≤ M + 1) (s : ℂ)
    (hslo : 1 ≤ s.re) (hshi : s.re ≤ 2)
    (htlo : 1 ≤ |s.im|) (hthi : |s.im| ≤ (M : ℝ)) :
    ‖DirichletCharacter.LFunctionTrivChar q s‖ ≤ zetaB * logScale (M + 1) ^ 2 := by
  have hs1 : s ≠ 1 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [one_im] at hi
    rw [hi, abs_zero] at htlo
    norm_num at htlo
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hL : 1 ≤ logScale (M + 1) := logScale_ge_one (M + 1)
  have hlo : 1 - 1 / (2 * logScale (M + 1)) ≤ s.re := by
    have hn : 0 ≤ 1 / (2 * logScale (M + 1)) := by positivity
    linarith
  have hz := norm_zeta_le_logScale M hM s hlo hshi htlo hthi
  have hp := norm_principal_euler_factor_le q M hq hqM s hslo
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hs1, norm_mul]
  calc
    _ ≤ logScale (M + 1) * (zetaB * logScale (M + 1)) := by
      apply mul_le_mul hp _ (norm_nonneg _) (by linarith)
      simpa [zetaB] using hz
    _ = _ := by ring

#print axioms norm_principal_factor_le
#print axioms norm_principal_euler_factor_le
#print axioms norm_principal_LFunction_le_logScale_sq
end GPY.PrincipalVerticalBound

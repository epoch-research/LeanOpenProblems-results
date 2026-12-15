import Submission.Erdos975QuadraticHarmonic

/-!
# Explicit evaluation of the quadratic root mean

This file is optional for positivity: it combines the already established
local correction factors `1 - p⁻²` with Mathlib's Euler product and value of
`ζ(2)`.  No extra analytic or number-theoretic hypotheses are introduced.
-/

open Polynomial Filter Finset Topology Nat Asymptotics
namespace Erdos975QuadraticArithmetic

open Erdos975SourceAudit

/-- The complex-cast weighted correction remains multiplicative. -/
lemma squareMoebius_complex_weight_multiplicative :
    (complexCoe (divideByIndex squareMoebius)).IsMultiplicative := by
  have hf := divideByIndex_multiplicative _ squareMoebius_multiplicative
  refine ⟨?_, ?_⟩
  · rw [complexCoe_apply, hf.map_one]
    norm_num
  · intro m n hmn
    rw [complexCoe_apply, hf.map_mul_of_coprime hmn, Complex.ofReal_mul]
    rfl

lemma squareMoebius_complex_weight_summable :
    Summable (fun n : ℕ ↦ ‖complexCoe (divideByIndex squareMoebius) n‖) := by
  simpa only [complexCoe_apply, Complex.norm_real, divideByIndex_apply] using
    squareMoebius_weight_summable

/-- The complex local factor of the correction agrees with the reciprocal
zeta Euler factor at `s = 2`. -/
lemma squareMoebius_complex_local (p : Nat.Primes) :
    (∑' k : ℕ, complexCoe (divideByIndex squareMoebius) ((p : ℕ) ^ k)) =
      1 - (((p : ℕ) : ℂ) ^ (-2 : ℂ)) := by
  calc
    (∑' k : ℕ, complexCoe (divideByIndex squareMoebius) ((p : ℕ) ^ k)) =
        ((∑' k : ℕ, squareMoebius ((p : ℕ) ^ k) /
          (((p : ℕ) ^ k : ℕ) : ℝ)) : ℝ) := by
      rw [Complex.ofReal_tsum]
      apply tsum_congr
      intro k
      simp only [complexCoe_apply, divideByIndex_apply]
    _ = ((1 - 1 / ((p : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by rw [squareMoebius_local_sum]
    _ = 1 - (((p : ℕ) : ℂ) ^ (-2 : ℂ)) := by
      simp [Complex.cpow_neg, Complex.cpow_ofNat, one_div]

/-- Globally the correction equals the reciprocal of the zeta Euler product. -/
lemma squareMoebius_weight_eq_zeta_two_inv :
    (((∑' n : ℕ, squareMoebius n / (n : ℝ)) : ℝ) : ℂ) = (riemannZeta 2)⁻¹ := by
  have heuler := squareMoebius_complex_weight_multiplicative.eulerProduct_tprod
    squareMoebius_complex_weight_summable
  have hprod :
      (∏' p : Nat.Primes, (1 - (((p : ℕ) : ℂ) ^ (-2 : ℂ)))) = (riemannZeta 2)⁻¹ := by
    have hs : 1 < (2 : ℂ).re := by norm_num
    have hz : riemannZeta (2 : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
    have h := (riemannZeta_eulerProduct_hasProd hs).inv₀ hz
    simpa only [inv_inv] using h.tprod_eq
  calc
    (((∑' n : ℕ, squareMoebius n / (n : ℝ)) : ℝ) : ℂ) =
        ∑' n : ℕ, complexCoe (divideByIndex squareMoebius) n := by
      rw [Complex.ofReal_tsum]
      apply tsum_congr
      intro n
      simp only [complexCoe_apply, divideByIndex_apply]
    _ = ∏' p : Nat.Primes,
        ∑' k : ℕ, complexCoe (divideByIndex squareMoebius) ((p : ℕ) ^ k) := heuler.symm
    _ = ∏' p : Nat.Primes, (1 - (((p : ℕ) : ℂ) ^ (-2 : ℂ))) :=
      tprod_congr squareMoebius_complex_local
    _ = (riemannZeta 2)⁻¹ := hprod

/-- The square-supported Möbius factor is `6 / π²`. -/
theorem squareMoebius_weight_value :
    (∑' n : ℕ, squareMoebius n / (n : ℝ)) = 6 / Real.pi ^ 2 := by
  apply Complex.ofReal_injective
  calc
    (((∑' n : ℕ, squareMoebius n / (n : ℝ)) : ℝ) : ℂ) = (riemannZeta 2)⁻¹ :=
      squareMoebius_weight_eq_zeta_two_inv
    _ = ((Real.pi : ℂ) ^ 2 / 6)⁻¹ := by rw [riemannZeta_two]
    _ = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
      simp [inv_div]

/-- The positive root-mean constant actually equals `3 / (2π)`. -/
theorem quadraticRootMean_eq : quadraticRootMean = 3 / (2 * Real.pi) := by
  rw [quadraticRootMean, squareMoebius_weight_value]
  field_simp [Real.pi_ne_zero]
  ring

/-- Explicit version of the ordinary quadratic root mean. -/
theorem quadraticRoot_mean_exact :
    Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q) / (N : ℝ))
      atTop (𝓝 (3 / (2 * Real.pi))) := by
  simpa only [quadraticRootMean_eq] using quadraticRoot_mean

/-- Explicit natural-cutoff harmonic root mean. -/
theorem quadraticRoot_harmonic_exact :
    Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q / (q : ℝ)) /
        Real.log (N : ℝ)) atTop (𝓝 (3 / (2 * Real.pi))) := by
  simpa only [quadraticRootMean_eq] using quadraticRoot_harmonic

/-- Explicit real-cutoff harmonic root mean. -/
theorem quadraticRoot_harmonic_real_exact :
    Tendsto (fun x : ℝ ↦
      (∑ q ∈ Finset.Icc 1 ⌊x⌋₊, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q / (q : ℝ)) /
        Real.log x) atTop (𝓝 (3 / (2 * Real.pi))) := by
  simpa only [quadraticRootMean_eq] using quadraticRoot_harmonic_real

#print axioms squareMoebius_weight_value
#print axioms quadraticRootMean_eq
#print axioms quadraticRoot_mean_exact
#print axioms quadraticRoot_harmonic_exact
#print axioms quadraticRoot_harmonic_real_exact
end Erdos975QuadraticArithmetic

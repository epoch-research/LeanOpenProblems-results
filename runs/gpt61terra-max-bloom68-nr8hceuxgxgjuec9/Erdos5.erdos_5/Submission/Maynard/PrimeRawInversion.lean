import Submission.Maynard.PrimeCollisionExpansion
import Submission.Maynard.PrimeInversion

/-!
# Unnormalized prime-coordinate inversion

The prime Selberg transform itself, not just the transform multiplied by
`μ(u)g(u)`, has an exact expression in the prescribed mass `y` variables.
In particular no division by `g`, and no restriction at the prime `2`, is
needed.  This formula is the starting point for uniform estimates of both
the prime-coordinate slice and the collision tail.
-/

open Finset
open scoped BigOperators

namespace Maynard.PrimeRawInversion

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.PrimeDiagonal
open Maynard.PrimeCollisionExpansion Maynard.PrimeInversion GPY.DivisorHarmonic

/-- Exact `y`-expansion of the unnormalized prime Selberg transform. -/
theorem primeInner_coefficient_expansion {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (i : Fin k) (u : Fin k → ℕ) :
    primeInner (validVectors k R W) (coefficient Y y) i u =
      ∑ r ∈ Y, (y r / vectorPhi r) * primeIntervalKernel i u r := by
  classical
  let D := validVectors k R W
  rw [primeInner_eq_sum]
  calc
    _ = ∑ d ∈ D, ∑ r ∈ Y,
        if VectorDvd u d ∧ VectorDvd d r ∧ d i = 1 then
          (y r / vectorPhi r) * vectorWeightedMu d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [coefficient_div_vectorPhi Y y d]
      rw [Finset.mul_sum]
      by_cases hud : VectorDvd u d ∧ d i = 1
      · simp only [hud, if_true]
        apply Finset.sum_congr rfl
        intro r hr
        by_cases hdr : VectorDvd d r <;> simp [hud.1, hud.2, hdr, mul_comm]
      · simp only [hud, if_false]
        apply Eq.symm
        apply Finset.sum_eq_zero
        intro r hr
        have hn : ¬ (VectorDvd u d ∧ VectorDvd d r ∧ d i = 1) :=
          fun h => hud ⟨h.1, h.2.2⟩
        simp [hn]
    _ = ∑ r ∈ Y, ∑ d ∈ D,
        if VectorDvd u d ∧ VectorDvd d r ∧ d i = 1 then
          (y r / vectorPhi r) * vectorWeightedMu d else 0 := by rw [Finset.sum_comm]
    _ = ∑ r ∈ Y, (y r / vectorPhi r) * primeIntervalKernel i u r := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [← valid_weighted_interval i u r (hY hr), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h : VectorDvd u d ∧ VectorDvd d r ∧ d i = 1 <;> simp [h]

/-- The usual prime dual variable is the Möbius-`g` multiple of the
unnormalized transform. -/
theorem primeDualY_eq_multiplier_primeInner {k : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (i : Fin k) (u : Fin k → ℕ) :
    primeDualY D coeff i u =
      Maynard.DualDiagonal.vectorMu u * Maynard.PrimeKernel.vectorG u * primeInner D coeff i u := by
  rw [primeInner_eq_sum]
  rfl

#print axioms primeInner_coefficient_expansion
#print axioms primeDualY_eq_multiplier_primeInner

end Maynard.PrimeRawInversion

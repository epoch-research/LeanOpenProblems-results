import Submission.Maynard.PrimeSliceEstimate
import Submission.Maynard.PrimeCollisionBudget

/-!
# Weighted control of the prime slice error

The pointwise off-slice bound retains the local factor `g(u) B(u)` rather
than discarding it.  The same factor controls the complete prime dual
variable.  These estimates are valid even when `g(u)=0`; they provide the
arithmetic weight needed to sum the error over the prime diagonal.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.PrimeSliceWeightedError

open Maynard.CoefficientSupport Maynard.CoefficientBounds Maynard.IdealDiagonal
open Maynard.DualDiagonal Maynard.PrimeKernel Maynard.PrimeDiagonal
open Maynard.PrimeInversion Maynard.PrimeSlice Maynard.PrimeGWeights
open Maynard.PrimeCollisionExpansion Maynard.PrimeRawInversion Maynard.PrimeInnerBounds
open Maynard.PrimeInnerSum Maynard.PrimeOffSlice Maynard.PrimeSliceEstimate
open Maynard.CollisionBudget Maynard.CollisionBound Maynard.TotientWeights
open Maynard.PrimeBWeights Maynard.PrimeCollisionBound Maynard.PrimeCollisionBudget
open GPY.DivisorHarmonic

/-- The complete prime dual variable keeps a local factor `g(u) B(u)`. -/
theorem abs_primeDualY_le_weighted_budget {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (i : Fin k) {u : Fin k → ℕ} (hu : u ∈ validVectors k R W) :
    |primeDualY (validVectors k R W) (coefficient Y y) i u| ≤
      (vectorG u * vectorB u) *
        (harmonicSum W R * edgeSum W R ^ (k - 1)) := by
  rw [primeDualY_eq_multiplier_primeInner, abs_mul, abs_mul,
    abs_of_nonneg (vectorG_nonneg u)]
  have hinner := abs_primeInner_coefficient_le Y y hY hy i hu
  calc
    _ ≤ 1 * vectorG u * (vectorB u *
        (harmonicSum W R * edgeSum W R ^ (k - 1))) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (abs_vectorMu_le_one u) (vectorG_nonneg u)
      · exact hinner
      · exact abs_nonneg _
      · simpa only [one_mul] using vectorG_nonneg u
    _ = _ := by ring

/-- The off-slice contribution retains the same local `g(u) B(u)` factor. -/
theorem abs_offSliceRemainder_le_weighted_budget {k R W D : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) (i : Fin k) {u : Fin k → ℕ}
    (hu : u ∈ validVectors k R W) (hui : u i = 1) :
    |offSliceRemainder Y y i u| ≤
      (vectorG u * vectorB u) *
        (((k - 1 : ℕ) : ℝ) * harmonicSum W R * edgeTail W D R *
          edgeSum W R ^ (k - 2)) := by
  classical
  let T := Y.filter (fun r => VectorDvd u r ∧ ¬ SameOffCoordinate i u r)
  let A : ℝ := ((k - 1 : ℕ) : ℝ) * harmonicSum W R * edgeTail W D R *
    edgeSum W R ^ (k - 2)
  have hsum : (∑ r ∈ Y, if SameOffCoordinate i u r then 0 else
      (y r / vectorPhi r) * primeIntervalKernel i u r) =
      ∑ r ∈ T, (y r / vectorPhi r) * primeIntervalKernel i u r := by
    dsimp [T]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hoff : SameOffCoordinate i u r
    · simp [hoff]
    · by_cases hur : VectorDvd u r
      · simp [hoff, hur]
      · have hk : primeIntervalKernel i u r = 0 := by rw [primeIntervalKernel_eq]; simp [hur]
        simp [hoff, hur, hk]
  have hinner : |∑ r ∈ T, (y r / vectorPhi r) * primeIntervalKernel i u r| ≤
      vectorB u * A := by
    calc
      _ ≤ ∑ r ∈ T, |(y r / vectorPhi r) * primeIntervalKernel i u r| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ T, vectorB u * quotientWeight W i (quotientVector u r) := by
        apply Finset.sum_le_sum
        intro r hr
        exact abs_prime_summand_le hu (hY (Finset.mem_filter.mp hr).1)
          (Finset.mem_filter.mp hr).2.1 i hui (y r) (hy r (Finset.mem_filter.mp hr).1)
      _ = vectorB u * ∑ r ∈ T, quotientWeight W i (quotientVector u r) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_offslice_quotients_le Y hY hW i hu)
        (vectorB_nonneg u)
  unfold offSliceRemainder
  rw [hsum, abs_mul, abs_mul, abs_of_nonneg (vectorG_nonneg u)]
  calc
    _ ≤ 1 * vectorG u * (vectorB u * A) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (abs_vectorMu_le_one u) (vectorG_nonneg u)
      · exact hinner
      · exact abs_nonneg _
      · simpa only [one_mul] using vectorG_nonneg u
    _ = _ := by ring

/-- Prime dual variables for coefficients supported on valid vectors vanish
outside the valid-vector support. -/
theorem primeDualY_eq_zero_of_not_valid {k R W : ℕ}
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k) {u : Fin k → ℕ}
    (hu : u ∉ validVectors k R W) :
    primeDualY (validVectors k R W) coeff i u = 0 := by
  unfold primeDualY
  have hz : (∑ d ∈ validVectors k R W,
      if VectorDvd u d ∧ d i = 1 then coeff d / vectorPhi d else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    have hno : ¬ (VectorDvd u d ∧ d i = 1) := fun h => hu (valid_of_vectorDvd hd h.1)
    simp [hno]
  rw [hz, mul_zero]

/-- On a selected dual vector, the factor multiplying the main slice is
exactly the local product `g(u) B(u)`, also when it vanishes. -/
theorem sliceFactor_eq_vectorG_mul_vectorB {k : ℕ} (i : Fin k)
    (u : Fin k → ℕ) (hui : u i = 1) :
    sliceFactor i u = vectorG u * vectorB u := by
  classical
  unfold sliceFactor vectorG vectorB
  rw [← Finset.prod_mul_distrib]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
    (fun j => primeG (u j) * B (u j)) (Finset.mem_univ i)]
  simp only [hui, primeG_multiplicative.map_one, B_one, mul_one, one_mul]
  apply Finset.prod_congr rfl
  intro j hj
  unfold B
  ring

#print axioms abs_primeDualY_le_weighted_budget
#print axioms abs_offSliceRemainder_le_weighted_budget
#print axioms primeDualY_eq_zero_of_not_valid
#print axioms sliceFactor_eq_vectorG_mul_vectorB

end Maynard.PrimeSliceWeightedError

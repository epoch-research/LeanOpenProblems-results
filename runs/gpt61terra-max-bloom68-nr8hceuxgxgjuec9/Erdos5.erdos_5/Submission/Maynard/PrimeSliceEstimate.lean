import Submission.Maynard.PrimeOffSlice

/-!
# Uniform prime-coordinate slice estimate

The exact prime dual variable equals its principal one-dimensional slice
plus an error bounded uniformly by `C_k (1+log R)/√D` when the wheel
contains the primes through `D`.  This holds for any bounded finite `y`
data, without dividing by `g` and without assuming a smooth test function.
The principal slice itself is not evaluated here.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.PrimeSliceEstimate

open Maynard.CoefficientSupport Maynard.CoefficientBounds Maynard.IdealDiagonal
open Maynard.DualDiagonal Maynard.PrimeKernel Maynard.PrimeDiagonal
open Maynard.PrimeInversion Maynard.PrimeSlice Maynard.PrimeGWeights
open Maynard.PrimeCollisionExpansion Maynard.PrimeRawInversion Maynard.PrimeInnerBounds
open Maynard.PrimeInnerSum Maynard.PrimeOffSlice Maynard.CollisionBudget
open Maynard.CollisionBound Maynard.TotientWeights
open GPY.DivisorHarmonic GPY.DivisorSquareTail GPY.ScaleBounds

/-- The quotient-weight budget for all retained off-slice multiples. -/
theorem sum_offslice_quotients_le {k R W D : ℕ}
    (Y : Finset (Fin k → ℕ)) (hY : Y ⊆ validVectors k R W)
    (hW : ContainsSmallPrimes W D) (i : Fin k) {u : Fin k → ℕ}
    (hu : u ∈ validVectors k R W) :
    (∑ r ∈ Y.filter (fun r => VectorDvd u r ∧ ¬ SameOffCoordinate i u r),
      quotientWeight W i (quotientVector u r)) ≤
      ((k - 1 : ℕ) : ℝ) * harmonicSum W R * edgeTail W D R *
        edgeSum W R ^ (k - 2) := by
  classical
  let T := Y.filter (fun r => VectorDvd u r ∧ ¬ SameOffCoordinate i u r)
  let Q := T.image (quotientVector u)
  have hT : ∀ r ∈ T, VectorDvd u r := fun r hr => (Finset.mem_filter.mp hr).2.1
  have hinj := quotientVector_injOn u T hT
  have hQ : Q ⊆ boxTuples k R := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact quotientVector_mem_box hu (hY (Finset.mem_filter.mp hr).1) (hT r hr)
  calc
    _ ≤ ∑ r ∈ T, quotientWeight W i (quotientVector u r) *
        offLargeCount D i (quotientVector u r) := by
      apply Finset.sum_le_sum
      intro r hr
      have hrY := (Finset.mem_filter.mp hr).1
      have hoff := (Finset.mem_filter.mp hr).2.2
      have hc := one_le_offLargeCount i (quotientVector u r)
        (exists_large_off_quotient hu (hY hrY) (hT r hr) hW i hoff)
      have hw := quotientWeight_nonneg W i (quotientVector u r)
      nlinarith
    _ = ∑ q ∈ Q, quotientWeight W i q * offLargeCount D i q := by
      rw [Finset.sum_image hinj]
    _ ≤ ∑ q ∈ boxTuples k R, quotientWeight W i q * offLargeCount D i q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hQ
      intro q hq hnot
      exact mul_nonneg (quotientWeight_nonneg W i q) (offLargeCount_nonneg D i q)
    _ = _ := sum_quotientWeight_large_count i

/-- Finite off-slice bound in terms of the scalar large-quotient tail. -/
theorem abs_offSliceRemainder_le_budget {k R W D : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) (i : Fin k) {u : Fin k → ℕ}
    (hu : u ∈ validVectors k R W) (hui : u i = 1) :
    |offSliceRemainder Y y i u| ≤
      ((k - 1 : ℕ) : ℝ) * harmonicSum W R * edgeTail W D R *
        edgeSum W R ^ (k - 2) := by
  classical
  let T := Y.filter (fun r => VectorDvd u r ∧ ¬ SameOffCoordinate i u r)
  let A : ℝ := ((k - 1 : ℕ) : ℝ) * harmonicSum W R * edgeTail W D R *
    edgeSum W R ^ (k - 2)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (harmonicSum_nonneg W R)) (edgeTail_nonneg W D R))
      (pow_nonneg (edgeSum_nonneg W R) _)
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
    _ = (vectorG u * vectorB u) * A := by ring
    _ ≤ 1 * A := mul_le_mul_of_nonneg_right (vectorG_mul_vectorB_le_one hu) hA
    _ = _ := one_mul _

/-- Dimension-only constant for the off-slice error. -/
noncomputable def offSliceConstant (k : ℕ) : ℝ :=
  ((k - 1 : ℕ) : ℝ) * (∑' n : ℕ, squareWeight 2 n) *
    Real.sqrt (∑' n : ℕ, squareWeight 16 n) *
      (∑' n : ℕ, squareWeight 4 n) ^ (k - 2)

/-- Quantitative off-slice estimate, uniform in the bounded `y` data. -/
theorem abs_offSliceRemainder_le {k R W D : ℕ} (hD : 0 < D)
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) (i : Fin k) {u : Fin k → ℕ}
    (hu : u ∈ validVectors k R W) (hui : u i = 1) :
    |offSliceRemainder Y y i u| ≤
      offSliceConstant k * logScale R * Real.sqrt (1 / (D : ℝ)) := by
  have hbase := abs_offSliceRemainder_le_budget Y y hY hy hW i hu hui
  have hH := harmonicSum_le_constant_logScale W R
  have hE := edgeSum_le_constant W R
  have hT := edgeTail_le_sqrt (W := W) (R := R) hD
  have hH0 := harmonicSum_nonneg W R
  have hE0 := edgeSum_nonneg W R
  have hT0 := edgeTail_nonneg W D R
  have hC2 : 0 ≤ ∑' n : ℕ, squareWeight 2 n := tsum_nonneg (squareWeight_nonneg 2)
  have hC4 : 0 ≤ ∑' n : ℕ, squareWeight 4 n := tsum_nonneg (squareWeight_nonneg 4)
  have hL : 0 ≤ logScale R := le_trans (by norm_num) (logScale_ge_one R)
  calc
    _ ≤ ((k - 1 : ℕ) : ℝ) * harmonicSum W R * edgeTail W D R *
        edgeSum W R ^ (k - 2) := hbase
    _ ≤ ((k - 1 : ℕ) : ℝ) * ((∑' n : ℕ, squareWeight 2 n) * logScale R) *
        (Real.sqrt (∑' n : ℕ, squareWeight 16 n) * Real.sqrt (1 / (D : ℝ))) *
        (∑' n : ℕ, squareWeight 4 n) ^ (k - 2) := by gcongr
    _ = _ := by unfold offSliceConstant; ring

/-- The actual prime dual variable differs from the principal slice by the
same uniformly bounded error. -/
theorem abs_primeDualY_sub_slice_le {k R W D : ℕ} (hD : 0 < D)
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) (i : Fin k) {u : Fin k → ℕ}
    (hu : u ∈ validVectors k R W) (hui : u i = 1) :
    |primeDualY (validVectors k R W) (coefficient Y y) i u -
      sliceFactor i u * sliceSum Y y i u| ≤
        offSliceConstant k * logScale R * Real.sqrt (1 / (D : ℝ)) := by
  rw [primeDualY_eq_slice_add_remainder Y y hY i u hu hui]
  simpa using abs_offSliceRemainder_le hD Y y hY hy hW i hu hui

#print axioms sum_offslice_quotients_le
#print axioms abs_offSliceRemainder_le_budget
#print axioms abs_offSliceRemainder_le
#print axioms abs_primeDualY_sub_slice_le

end Maynard.PrimeSliceEstimate

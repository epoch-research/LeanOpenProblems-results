import Submission.Maynard.PrimeInnerBounds

/-!
# Sharp-order prime dual-variable bound

An injective quotient-vector reindexing reduces the absolute prime Selberg
transform to a product of one reciprocal-totient sum and `k-1` convergent
reciprocal-totient-square sums.  Consequently the usual prime dual variables
are uniformly `O_k(1+log R)` for arbitrary bounded mass `y` data.  No
Riemann-sum asymptotic or collision estimate is used.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.PrimeInnerSum

open Maynard.CoefficientSupport Maynard.CoefficientBounds Maynard.IdealDiagonal
open Maynard.DualDiagonal Maynard.PrimeKernel Maynard.PrimeDiagonal
open Maynard.PrimeInversion Maynard.PrimeSlice Maynard.PrimeGWeights
open Maynard.PrimeCollisionExpansion Maynard.PrimeRawInversion Maynard.PrimeInnerBounds
open Maynard.CollisionBudget Maynard.CollisionBound Maynard.TotientWeights
open GPY.DivisorHarmonic GPY.DivisorSquareTail GPY.ScaleBounds

/-- The complete quotient box factors into one harmonic sum and `k-1`
square-reciprocal sums. -/
theorem sum_quotientWeight {k : ℕ} (W R : ℕ) (i : Fin k) :
    (∑ q ∈ boxTuples k R, quotientWeight W i q) =
      harmonicSum W R * edgeSum W R ^ (k - 1) := by
  classical
  let f : Fin k → ℕ → ℝ := fun j n =>
    if j = i then harmonicWeight W n else edgeWeight W n
  have heq : (∑ q ∈ boxTuples k R, quotientWeight W i q) =
      ∏ j : Fin k, ∑ n ∈ Finset.Icc 1 R, f j n := by
    change (∑ q ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 R),
      ∏ j : Fin k, f j (q j)) = _
    exact Finset.sum_prod_piFinset (Finset.Icc 1 R) f
  rw [heq, ← Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
    (fun j => ∑ n ∈ Finset.Icc 1 R, f j n) (Finset.mem_univ i)]
  have hi : (∑ n ∈ Finset.Icc 1 R, f i n) = harmonicSum W R := by
    simp [f, harmonicSum]
  rw [hi]
  congr 1
  calc
    _ = ∏ _j ∈ (Finset.univ : Finset (Fin k)).erase i, edgeSum W R := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [f, hji, edgeSum]
    _ = _ := by simp [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]

/-- The quotient weights over arbitrary allowed multiples are bounded by
the complete box. -/
theorem sum_multiples_quotientWeight_le {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (hY : Y ⊆ validVectors k R W)
    {u : Fin k → ℕ} (hu : u ∈ validVectors k R W) (i : Fin k) :
    (∑ r ∈ Y.filter (VectorDvd u), quotientWeight W i (quotientVector u r)) ≤
      harmonicSum W R * edgeSum W R ^ (k - 1) := by
  classical
  let T := Y.filter (VectorDvd u)
  let Q := T.image (quotientVector u)
  have hT : ∀ r ∈ T, VectorDvd u r := fun r hr => (Finset.mem_filter.mp hr).2
  have hinj := quotientVector_injOn u T hT
  have hQ : Q ⊆ boxTuples k R := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact quotientVector_mem_box hu (hY (Finset.mem_filter.mp hr).1) (hT r hr)
  calc
    _ = ∑ q ∈ Q, quotientWeight W i q := by rw [Finset.sum_image hinj]
    _ ≤ ∑ q ∈ boxTuples k R, quotientWeight W i q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hQ
      intro q hq hnot
      exact quotientWeight_nonneg W i q
    _ = _ := sum_quotientWeight W R i

/-- The unnormalized prime transform is bounded by one harmonic sum times
the local `n/φ(n)²` product. -/
theorem abs_primeInner_coefficient_le {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (i : Fin k) {u : Fin k → ℕ} (hu : u ∈ validVectors k R W) :
    |primeInner (validVectors k R W) (coefficient Y y) i u| ≤
      vectorB u * (harmonicSum W R * edgeSum W R ^ (k - 1)) := by
  classical
  by_cases hui : u i = 1
  · rw [primeInner_coefficient_expansion Y y hY i u]
    let T := Y.filter (VectorDvd u)
    have hfilter : (∑ r ∈ Y, |(y r / vectorPhi r) * primeIntervalKernel i u r|) =
        ∑ r ∈ T, |(y r / vectorPhi r) * primeIntervalKernel i u r| := by
      dsimp [T]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r hr
      by_cases hur : VectorDvd u r
      · simp [hur]
      · have hk : primeIntervalKernel i u r = 0 := by
          rw [primeIntervalKernel_eq]
          simp [hur]
        simp [hur, hk]
    calc
      _ ≤ ∑ r ∈ Y, |(y r / vectorPhi r) * primeIntervalKernel i u r| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ T, |(y r / vectorPhi r) * primeIntervalKernel i u r| := hfilter
      _ ≤ ∑ r ∈ T, vectorB u * quotientWeight W i (quotientVector u r) := by
        apply Finset.sum_le_sum
        intro r hr
        exact abs_prime_summand_le hu (hY (Finset.mem_filter.mp hr).1)
          (Finset.mem_filter.mp hr).2 i hui (y r) (hy r (Finset.mem_filter.mp hr).1)
      _ = vectorB u * ∑ r ∈ T, quotientWeight W i (quotientVector u r) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_multiples_quotientWeight_le Y hY hu i) (vectorB_nonneg u)
  · rw [primeInner_eq_zero_of_coord_ne_one _ _ i u hui, abs_zero]
    exact mul_nonneg (vectorB_nonneg u)
      (mul_nonneg (harmonicSum_nonneg W R) (pow_nonneg (edgeSum_nonneg W R) _))

/-- The local `g` product cancels the `B` factor, with no division by `g`. -/
theorem vectorG_mul_vectorB_le_one {k R W : ℕ} {u : Fin k → ℕ}
    (hu : u ∈ validVectors k R W) : vectorG u * vectorB u ≤ 1 := by
  unfold vectorG vectorB
  rw [← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ _j : Fin k, (1 : ℝ) := by
      apply Finset.prod_le_prod
      · intro j hj
        exact mul_nonneg (primeG_nonneg _) (B_nonneg _)
      · intro j hj
        apply primeG_mul_B_le_one
        exact Squarefree.squarefree_of_dvd (Finset.dvd_prod_of_mem u (Finset.mem_univ j))
          (mem_validVectors_iff.mp hu).2.2.1
    _ = 1 := by simp

/-- Uniform sharp-order finite bound on the transformed prime `y` variables. -/
theorem abs_primeDualY_coefficient_le_budget {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (i : Fin k) {u : Fin k → ℕ} (hu : u ∈ validVectors k R W) :
    |primeDualY (validVectors k R W) (coefficient Y y) i u| ≤
      harmonicSum W R * edgeSum W R ^ (k - 1) := by
  rw [primeDualY_eq_multiplier_primeInner, abs_mul, abs_mul,
    abs_of_nonneg (vectorG_nonneg u)]
  have hinner := abs_primeInner_coefficient_le Y y hY hy i hu
  have hA : 0 ≤ harmonicSum W R * edgeSum W R ^ (k - 1) :=
    mul_nonneg (harmonicSum_nonneg W R) (pow_nonneg (edgeSum_nonneg W R) _)
  calc
    _ ≤ 1 * vectorG u * (vectorB u *
        (harmonicSum W R * edgeSum W R ^ (k - 1))) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (abs_vectorMu_le_one u) (vectorG_nonneg u)
      · exact hinner
      · exact abs_nonneg _
      · simpa only [one_mul] using vectorG_nonneg u
    _ = (vectorG u * vectorB u) *
        (harmonicSum W R * edgeSum W R ^ (k - 1)) := by ring
    _ ≤ 1 * (harmonicSum W R * edgeSum W R ^ (k - 1)) :=
      mul_le_mul_of_nonneg_right (vectorG_mul_vectorB_le_one hu) hA
    _ = _ := one_mul _

/-- Dimension-only constant for the prime dual-variable bound. -/
noncomputable def primeDualConstant (k : ℕ) : ℝ :=
  (∑' n : ℕ, squareWeight 2 n) * (∑' n : ℕ, squareWeight 4 n) ^ (k - 1)

/-- For any bounded `y` data and allowed dual vector, the prime dual
variable is `O_k(1+log R)` uniformly in `W`. -/
theorem abs_primeDualY_coefficient_le_log {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (i : Fin k) {u : Fin k → ℕ} (hu : u ∈ validVectors k R W) :
    |primeDualY (validVectors k R W) (coefficient Y y) i u| ≤
      primeDualConstant k * logScale R := by
  have hH := harmonicSum_le_constant_logScale W R
  have hE := edgeSum_le_constant W R
  have hH0 := harmonicSum_nonneg W R
  have hE0 := edgeSum_nonneg W R
  calc
    _ ≤ harmonicSum W R * edgeSum W R ^ (k - 1) :=
      abs_primeDualY_coefficient_le_budget Y y hY hy i hu
    _ ≤ ((∑' n : ℕ, squareWeight 2 n) * logScale R) *
        (∑' n : ℕ, squareWeight 4 n) ^ (k - 1) := by
      exact mul_le_mul hH (pow_le_pow_left₀ hE0 hE _) (pow_nonneg hE0 _)
        (hH0.trans hH)
    _ = _ := by unfold primeDualConstant; ring

#print axioms sum_quotientWeight
#print axioms sum_multiples_quotientWeight_le
#print axioms abs_primeInner_coefficient_le
#print axioms vectorG_mul_vectorB_le_one
#print axioms abs_primeDualY_coefficient_le_budget
#print axioms abs_primeDualY_coefficient_le_log

end Maynard.PrimeInnerSum

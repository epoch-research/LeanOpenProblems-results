import Submission.Maynard.PrimeCollisionBudget

/-!
# Quantitative prime-coordinate collision estimate

Uniformly in the cutoff, wheel, selected coordinate, and bounded `y` data,
the true separated prime form differs from its exact independent-coordinate
`g`-diagonal by at most `C_k (1+log R)^(k+1)/√D` when the wheel contains
all primes through `D`.  The proof permits `g(2)=0` and does not evaluate
the diagonal or claim a positive sieve margin.
-/

open Finset
open scoped BigOperators ArithmeticFunction.omega

namespace Maynard.PrimeCollisionEstimate

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.SeparatedForms
open Maynard.PrimeDiagonal Maynard.PrimeInnerSum Maynard.PrimeBWeights
open Maynard.PrimeCollisionBudget Maynard.CollisionKernel Maynard.CollisionBudget
open Maynard.TotientWeights GPY.DivisorHarmonic GPY.DivisorSquareTail GPY.ScaleBounds

/-- An explicit finite dimension-only constant for prime collisions. -/
noncomputable def primeCollisionConstant (k : ℕ) : ℝ :=
  (primeDualConstant k) ^ 2 *
    ((∑' n : ℕ, squareWeight 4 n) * (∑' n : ℕ, squareWeight 2 n)) ^ (k - 1) *
      (Fintype.card (Edge k) : ℝ) * Real.sqrt (∑' n : ℕ, squareWeight 256 n) *
        (∑' n : ℕ, squareWeight 16 n) ^ (Fintype.card (Edge k) - 1)

/-- Power-saving estimate for cross-coordinate collisions in the separated
prime-coordinate form. -/
theorem abs_primeForm_sub_yDiagonal_le {k R W D : ℕ} (hR : 1 ≤ R) (hD : 0 < D)
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) (i : Fin k) :
    |primeForm (validVectors k R W) (coefficient Y y) i -
      ∑ u ∈ boxTuples k R,
        (primeDualY (validVectors k R W) (coefficient Y y) i u) ^ 2 /
          Maynard.PrimeKernel.vectorG u| ≤
      primeCollisionConstant k * logScale R ^ (k + 1) * Real.sqrt (1 / (D : ℝ)) := by
  have hbase := abs_primeForm_sub_yDiagonal_le_budget hR Y y hY hy hW i
  have hH := harmonicSum_le_constant_logScale W R
  have hE := edgeSum_le_constant W R
  have hB := BSum_le_constant_logScale W R
  have hE2 := BSquareSum_le_constant W R
  have hT := BSquareTail_le_sqrt (W := W) (R := R) hD
  have hH0 := harmonicSum_nonneg W R
  have hE0 := edgeSum_nonneg W R
  have hB0 := BSum_nonneg W R
  have hE20 := BSquareSum_nonneg W R
  have hT0 := BSquareTail_nonneg W D R
  have hC2 : 0 ≤ ∑' n : ℕ, squareWeight 2 n := tsum_nonneg (squareWeight_nonneg 2)
  have hC4 : 0 ≤ ∑' n : ℕ, squareWeight 4 n := tsum_nonneg (squareWeight_nonneg 4)
  have hC16 : 0 ≤ ∑' n : ℕ, squareWeight 16 n := tsum_nonneg (squareWeight_nonneg 16)
  have hL : 0 ≤ logScale R := le_trans (by norm_num) (logScale_ge_one R)
  have hA0 : 0 ≤ harmonicSum W R * edgeSum W R ^ (k - 1) :=
    mul_nonneg hH0 (pow_nonneg hE0 _)
  have hA : harmonicSum W R * edgeSum W R ^ (k - 1) ≤
      primeDualConstant k * logScale R := by
    calc
      _ ≤ ((∑' n : ℕ, squareWeight 2 n) * logScale R) *
          (∑' n : ℕ, squareWeight 4 n) ^ (k - 1) := by
        exact mul_le_mul hH (pow_le_pow_left₀ hE0 hE _) (pow_nonneg hE0 _)
          (mul_nonneg hC2 hL)
      _ = _ := by unfold primeDualConstant; ring
  have hAupper0 : 0 ≤ primeDualConstant k * logScale R := hA0.trans hA
  have hBupper0 : 0 ≤ (∑' n : ℕ, squareWeight 4 n) *
      (∑' n : ℕ, squareWeight 2 n) * logScale R :=
    mul_nonneg (mul_nonneg hC4 hC2) hL
  calc
    _ ≤ (harmonicSum W R * edgeSum W R ^ (k - 1)) ^ 2 * BSum W R ^ (k - 1) *
        (Fintype.card (Edge k) : ℝ) * BSquareTail W D R *
          BSquareSum W R ^ (Fintype.card (Edge k) - 1) := hbase
    _ ≤ (primeDualConstant k * logScale R) ^ 2 *
        (((∑' n : ℕ, squareWeight 4 n) * (∑' n : ℕ, squareWeight 2 n)) * logScale R) ^ (k - 1) *
        (Fintype.card (Edge k) : ℝ) *
        (Real.sqrt (∑' n : ℕ, squareWeight 256 n) * Real.sqrt (1 / (D : ℝ))) *
          (∑' n : ℕ, squareWeight 16 n) ^ (Fintype.card (Edge k) - 1) := by
      gcongr
    _ = _ := by
      have hexp : 2 + (k - 1) = k + 1 := by have := i.isLt; omega
      have hpow : logScale R ^ (k + 1) = logScale R ^ 2 * logScale R ^ (k - 1) := by
        rw [← pow_add, hexp]
      unfold primeCollisionConstant
      rw [mul_pow, mul_pow, hpow]
      ring

/-- Specialization to the actual normalized-log sampled Maynard coefficients. -/
theorem abs_sampled_primeForm_sub_yDiagonal_le {k R W D : ℕ} (hR : 1 ≤ R) (hD : 0 < D)
    (F : (Fin k → ℝ) → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hW : ContainsSmallPrimes W D) (i : Fin k) :
    |primeForm (validVectors k R W) (sampledCoefficient R W F) i -
      ∑ u ∈ boxTuples k R,
        (primeDualY (validVectors k R W) (sampledCoefficient R W F) i u) ^ 2 /
          Maynard.PrimeKernel.vectorG u| ≤
      primeCollisionConstant k * logScale R ^ (k + 1) * Real.sqrt (1 / (D : ℝ)) := by
  apply abs_primeForm_sub_yDiagonal_le hR hD (validVectors k R W) (sampledY R F)
    (fun _ h => h) _ hW i
  intro r hr
  exact sampledY_abs_le_one F hF r

#print axioms abs_primeForm_sub_yDiagonal_le
#print axioms abs_sampled_primeForm_sub_yDiagonal_le

end Maynard.PrimeCollisionEstimate

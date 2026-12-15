import Submission.Maynard.TotientWeights

/-!
# Quantitative cross-coordinate collision estimate

Combining the exact directed-edge expansion with the elementary scalar
reciprocal-totient estimates gives a power-saving finite bound.  Uniformly
in the cutoff `R`, wheel `W`, and any `y` data bounded by one, the separated
mass form differs from its exact `y` diagonal by at most a fixed constant
(depending only on `k`) times `(1+log R)^k / √D`, provided `W` contains
all primes up to `D`.  This does not evaluate the diagonal or the prime form.
-/

open Finset
open scoped BigOperators ArithmeticFunction.omega

namespace Maynard.MassCollisionEstimate

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.SeparatedForms
open Maynard.CollisionKernel Maynard.CollisionBudget Maynard.TotientWeights
open GPY.DivisorSquareTail GPY.ScaleBounds

/-- An explicit finite constant depending only on the dimension. -/
noncomputable def collisionConstant (k : ℕ) : ℝ :=
  (∑' n : ℕ, squareWeight 2 n) ^ k * (Fintype.card (Edge k) : ℝ) *
    Real.sqrt (∑' n : ℕ, squareWeight 16 n) *
      (∑' n : ℕ, squareWeight 4 n) ^ (Fintype.card (Edge k) - 1)

theorem collisionConstant_nonneg (k : ℕ) : 0 ≤ collisionConstant k := by
  unfold collisionConstant
  have h2 : 0 ≤ ∑' n : ℕ, squareWeight 2 n := tsum_nonneg (squareWeight_nonneg 2)
  have h4 : 0 ≤ ∑' n : ℕ, squareWeight 4 n := tsum_nonneg (squareWeight_nonneg 4)
  positivity

/-- Power-saving estimate for cross-coordinate collisions in the true
separated mass form. -/
theorem abs_massForm_sub_diagonal_le {k R W D : ℕ} (hR : 1 ≤ R) (hD : 0 < D)
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) :
    |massForm (validVectors k R W) (coefficient Y y) -
      ∑ u ∈ Y, (y u) ^ 2 / vectorPhi u| ≤
      collisionConstant k * logScale R ^ k * Real.sqrt (1 / (D : ℝ)) := by
  have hbase := abs_massForm_sub_diagonal_le_budget hR Y y hY hy hW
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
    _ ≤ (harmonicSum W R) ^ k * (Fintype.card (Edge k) : ℝ) * edgeTail W D R *
        edgeSum W R ^ (Fintype.card (Edge k) - 1) := hbase
    _ ≤ ((∑' n : ℕ, squareWeight 2 n) * logScale R) ^ k *
        (Fintype.card (Edge k) : ℝ) *
        (Real.sqrt (∑' n : ℕ, squareWeight 16 n) * Real.sqrt (1 / (D : ℝ))) *
        (∑' n : ℕ, squareWeight 4 n) ^ (Fintype.card (Edge k) - 1) := by
      gcongr
    _ = _ := by unfold collisionConstant; rw [mul_pow]; ring

/-- Specialization to the actual normalized-log sampled coefficients. -/
theorem abs_sampled_massForm_sub_diagonal_le {k R W D : ℕ} (hR : 1 ≤ R) (hD : 0 < D)
    (F : (Fin k → ℝ) → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hW : ContainsSmallPrimes W D) :
    |massForm (validVectors k R W) (sampledCoefficient R W F) -
      ∑ u ∈ validVectors k R W, (sampledY R F u) ^ 2 / vectorPhi u| ≤
      collisionConstant k * logScale R ^ k * Real.sqrt (1 / (D : ℝ)) := by
  apply abs_massForm_sub_diagonal_le hR hD (validVectors k R W) (sampledY R F)
    (fun _ h => h) _ hW
  intro r hr
  exact sampledY_abs_le_one F hF r

#print axioms collisionConstant_nonneg
#print axioms abs_massForm_sub_diagonal_le
#print axioms abs_sampled_massForm_sub_diagonal_le

end Maynard.MassCollisionEstimate

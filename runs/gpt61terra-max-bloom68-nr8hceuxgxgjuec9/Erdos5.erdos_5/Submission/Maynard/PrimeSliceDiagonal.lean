import Submission.Maynard.PrimeSliceWeightedError
import Submission.Maynard.RelativeErrors

/-!
# Summing the prime off-slice error

The ideal prime diagonal differs from its principal slice diagonal by an
explicit finite budget.  The proof retains `g(u) B(u)` in both the dual
variable and the off-slice error, and uses `g(u) B(u) ≤ 1` before summing.
It therefore remains valid at the zero local factor `g(2)=0`.  This module
bounds the error; it does not evaluate the principal slice itself.
-/

open Filter Finset Real
open scoped BigOperators Topology ArithmeticFunction.omega

namespace Maynard.PrimeSliceDiagonal

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.DualDiagonal
open Maynard.PrimeKernel Maynard.PrimeDiagonal Maynard.PrimeSlice Maynard.PrimeGWeights
open Maynard.PrimeInnerBounds Maynard.PrimeInnerSum Maynard.PrimeSliceEstimate
open Maynard.PrimeSliceWeightedError Maynard.PrimeBWeights Maynard.PrimeCollisionBound
open Maynard.PrimeCollisionBudget Maynard.CollisionBudget Maynard.TotientWeights
open Maynard.RelativeErrors Maynard.GrowingWheel Maynard.WheelRatio
open GPY.DivisorHarmonic GPY.DivisorSquareTail GPY.ScaleBounds

/-- Scalar budget for the full prime dual transform. -/
noncomputable def dualBudget (k W R : ℕ) : ℝ :=
  harmonicSum W R * edgeSum W R ^ (k - 1)

/-- Scalar budget for the off-slice transform. -/
noncomputable def offBudget (k W D R : ℕ) : ℝ :=
  ((k - 1 : ℕ) : ℝ) * harmonicSum W R * edgeTail W D R * edgeSum W R ^ (k - 2)

theorem dualBudget_nonneg (k W R : ℕ) : 0 ≤ dualBudget k W R :=
  mul_nonneg (harmonicSum_nonneg W R) (pow_nonneg (edgeSum_nonneg W R) _)

theorem offBudget_nonneg (k W D R : ℕ) : 0 ≤ offBudget k W D R := by
  unfold offBudget
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (harmonicSum_nonneg W R)) (edgeTail_nonneg W D R))
    (pow_nonneg (edgeSum_nonneg W R) _)

/-- A division-safe square-difference estimate.  The conclusion is valid
without assuming the local `g` factor is nonzero. -/
theorem abs_square_div_sub_square_div_le {a b g B A H : ℝ}
    (hg : 0 ≤ g) (hB : 0 ≤ B) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hlocal : g * B ≤ 1) (ha : |a| ≤ (g * B) * H)
    (hab : |a - b| ≤ (g * B) * A) :
    |a ^ 2 / g - b ^ 2 / g| ≤ B * A * (2 * H + A) := by
  by_cases hg0 : g = 0
  · simp only [hg0, div_zero, sub_zero, abs_zero]
    positivity
  · have hgp : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
    have hGB : 0 ≤ g * B := mul_nonneg hg hB
    have hb : |b| ≤ (g * B) * (H + A) := by
      have htri := abs_add_le a (b - a)
      have heq : b = a + (b - a) := by ring
      rw [← heq, abs_sub_comm b a] at htri
      nlinarith
    have hsum : |a + b| ≤ (g * B) * (2 * H + A) := by
      have htri := abs_add_le a b
      nlinarith
    have hprod := mul_le_mul hab hsum (abs_nonneg _) (mul_nonneg hGB hA)
    have hdiv := div_le_div_of_nonneg_right hprod hg
    have hrewrite : |a ^ 2 / g - b ^ 2 / g| = |a - b| * |a + b| / g := by
      rw [← sub_div, abs_div, abs_of_pos hgp, ← abs_mul]
      congr 1
      ring
    have heq : ((g * B) * A * ((g * B) * (2 * H + A))) / g =
        B * (g * B) * A * (2 * H + A) := by field_simp <;> ring
    have htail : B * (g * B) * A * (2 * H + A) ≤ B * A * (2 * H + A) := by
      have hnonneg : 0 ≤ B * A * (2 * H + A) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hlocal hnonneg]
    rw [hrewrite]
    exact hdiv.trans (by rw [heq]; exact htail)

/-- The principal prime-coordinate slice, before replacing its finite sums
by integrals. -/
noncomputable def principalPrimeDiagonal {k : ℕ} (R W : ℕ)
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ) (i : Fin k) : ℝ := by
  classical
  exact ∑ u ∈ (validVectors k R W).filter (fun u => u i = 1),
    (sliceFactor i u * sliceSum Y y i u) ^ 2 / vectorG u

/-- The full ideal prime diagonal is supported on valid vectors whose
selected coordinate is one. -/
theorem prime_yDiagonal_eq_selected {k R W : ℕ}
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k) :
    (∑ u ∈ boxTuples k R,
      (primeDualY (validVectors k R W) coeff i u) ^ 2 / vectorG u) =
    ∑ u ∈ (validVectors k R W).filter (fun u => u i = 1),
      (primeDualY (validVectors k R W) coeff i u) ^ 2 / vectorG u := by
  classical
  have hvbox : validVectors k R W ⊆ boxTuples k R := fun u hu => (Finset.mem_filter.mp hu).1
  calc
    _ = ∑ u ∈ validVectors k R W,
        (primeDualY (validVectors k R W) coeff i u) ^ 2 / vectorG u := by
      symm
      apply Finset.sum_subset hvbox
      intro u hu hnot
      rw [primeDualY_eq_zero_of_not_valid coeff i hnot]
      simp
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u hu
      by_cases hui : u i = 1
      · simp [hui]
      · rw [if_neg hui, primeDualY_eq_zero_of_coord_ne_one _ _ i u hui]
        simp

/-- A finite, unconditional `g`-diagonal versus principal-slice budget. -/
theorem abs_prime_yDiagonal_sub_principal_le_budget {k R W D : ℕ} (hR : 1 ≤ R)
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) (i : Fin k) :
    |(∑ u ∈ boxTuples k R,
        (primeDualY (validVectors k R W) (coefficient Y y) i u) ^ 2 / vectorG u) -
      principalPrimeDiagonal R W Y y i| ≤
      BSum W R ^ (k - 1) * offBudget k W D R *
        (2 * dualBudget k W R + offBudget k W D R) := by
  classical
  let S := (validVectors k R W).filter (fun u => u i = 1)
  let A := offBudget k W D R
  let H := dualBudget k W R
  have hA : 0 ≤ A := offBudget_nonneg _ _ _ _
  have hH : 0 ≤ H := dualBudget_nonneg _ _ _
  have hpoint (u : Fin k → ℕ) (hu : u ∈ S) :
      |(primeDualY (validVectors k R W) (coefficient Y y) i u) ^ 2 / vectorG u -
        (sliceFactor i u * sliceSum Y y i u) ^ 2 / vectorG u| ≤
      selectedBWeight W i u * (A * (2 * H + A)) := by
    have hu' := Finset.mem_filter.mp hu
    have hfull := abs_primeDualY_le_weighted_budget Y y hY hy i hu'.1
    change |primeDualY (validVectors k R W) (coefficient Y y) i u| ≤
      (vectorG u * vectorB u) * H at hfull
    have hoff := abs_offSliceRemainder_le_weighted_budget Y y hY hy hW i hu'.1 hu'.2
    change |offSliceRemainder Y y i u| ≤ (vectorG u * vectorB u) * A at hoff
    have hdiff : |primeDualY (validVectors k R W) (coefficient Y y) i u -
        sliceFactor i u * sliceSum Y y i u| ≤ (vectorG u * vectorB u) * A := by
      rw [primeDualY_eq_slice_add_remainder Y y hY i u hu'.1 hu'.2]
      simpa using hoff
    have h := abs_square_div_sub_square_div_le (vectorG_nonneg u) (vectorB_nonneg u) hA hH
      (vectorG_mul_vectorB_le_one hu'.1) hfull hdiff
    rw [selectedBWeight_of_valid i hu'.1 hu'.2]
    nlinarith
  have hSbox : S ⊆ boxTuples k R := by
    intro u hu
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
  have hsum : (∑ u ∈ S, selectedBWeight W i u) ≤ BSum W R ^ (k - 1) := by
    calc
      _ ≤ ∑ u ∈ boxTuples k R, selectedBWeight W i u := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hSbox
        intro u hu hnot
        exact selectedBWeight_nonneg W i u
      _ = _ := sum_selectedBWeight hR i
  have hcoef : 0 ≤ A * (2 * H + A) := by positivity
  rw [prime_yDiagonal_eq_selected]
  change |(∑ u ∈ S, (primeDualY (validVectors k R W) (coefficient Y y) i u) ^ 2 / vectorG u) -
    ∑ u ∈ S, (sliceFactor i u * sliceSum Y y i u) ^ 2 / vectorG u| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ u ∈ S, |(primeDualY (validVectors k R W) (coefficient Y y) i u) ^ 2 / vectorG u -
        (sliceFactor i u * sliceSum Y y i u) ^ 2 / vectorG u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ S, selectedBWeight W i u * (A * (2 * H + A)) :=
      Finset.sum_le_sum hpoint
    _ = (∑ u ∈ S, selectedBWeight W i u) * (A * (2 * H + A)) := by rw [Finset.sum_mul]
    _ ≤ BSum W R ^ (k - 1) * (A * (2 * H + A)) :=
      mul_le_mul_of_nonneg_right hsum hcoef
    _ = _ := by ring


/-- Dimension-only constant for the summed prime off-slice error. -/
noncomputable def sliceDiagonalConstant (k : ℕ) : ℝ :=
  ((∑' n : ℕ, squareWeight 4 n) * (∑' n : ℕ, squareWeight 2 n)) ^ (k - 1) *
    offSliceConstant k * (2 * primeDualConstant k + offSliceConstant k)

theorem primeDualConstant_nonneg (k : ℕ) : 0 ≤ primeDualConstant k := by
  unfold primeDualConstant
  exact mul_nonneg (tsum_nonneg (squareWeight_nonneg 2))
    (pow_nonneg (tsum_nonneg (squareWeight_nonneg 4)) _)

theorem offSliceConstant_nonneg (k : ℕ) : 0 ≤ offSliceConstant k := by
  unfold offSliceConstant
  have h2 : 0 ≤ ∑' n : ℕ, squareWeight 2 n := tsum_nonneg (squareWeight_nonneg 2)
  have h4 : 0 ≤ ∑' n : ℕ, squareWeight 4 n := tsum_nonneg (squareWeight_nonneg 4)
  positivity

theorem dualBudget_le_log (k W R : ℕ) :
    dualBudget k W R ≤ primeDualConstant k * logScale R := by
  have hH := harmonicSum_le_constant_logScale W R
  have hE := edgeSum_le_constant W R
  have hH0 := harmonicSum_nonneg W R
  have hE0 := edgeSum_nonneg W R
  have hC2 : 0 ≤ ∑' n : ℕ, squareWeight 2 n := tsum_nonneg (squareWeight_nonneg 2)
  have hC4 : 0 ≤ ∑' n : ℕ, squareWeight 4 n := tsum_nonneg (squareWeight_nonneg 4)
  have hL : 0 ≤ logScale R := le_trans (by norm_num) (logScale_ge_one R)
  unfold dualBudget primeDualConstant
  calc
    _ ≤ ((∑' n : ℕ, squareWeight 2 n) * logScale R) *
        (∑' n : ℕ, squareWeight 4 n) ^ (k - 1) := by gcongr
    _ = _ := by ring

theorem offBudget_le_log_sqrt {k W D R : ℕ} (hD : 0 < D) :
    offBudget k W D R ≤ offSliceConstant k * logScale R * Real.sqrt (1 / (D : ℝ)) := by
  have hH := harmonicSum_le_constant_logScale W R
  have hE := edgeSum_le_constant W R
  have hT := edgeTail_le_sqrt (W := W) (R := R) hD
  have hH0 := harmonicSum_nonneg W R
  have hE0 := edgeSum_nonneg W R
  have hT0 := edgeTail_nonneg W D R
  have hC2 : 0 ≤ ∑' n : ℕ, squareWeight 2 n := tsum_nonneg (squareWeight_nonneg 2)
  have hC4 : 0 ≤ ∑' n : ℕ, squareWeight 4 n := tsum_nonneg (squareWeight_nonneg 4)
  have hL : 0 ≤ logScale R := le_trans (by norm_num) (logScale_ge_one R)
  unfold offBudget offSliceConstant
  calc
    _ ≤ ((k - 1 : ℕ) : ℝ) * ((∑' n : ℕ, squareWeight 2 n) * logScale R) *
        (Real.sqrt (∑' n : ℕ, squareWeight 16 n) * Real.sqrt (1 / (D : ℝ))) *
        (∑' n : ℕ, squareWeight 4 n) ^ (k - 2) := by gcongr
    _ = _ := by ring

/-- A power-saving estimate for the summed prime off-slice error. -/
theorem abs_prime_yDiagonal_sub_principal_le {k R W D : ℕ} (hR : 1 ≤ R) (hD : 0 < D)
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) (i : Fin k) :
    |(∑ u ∈ boxTuples k R,
        (primeDualY (validVectors k R W) (coefficient Y y) i u) ^ 2 / vectorG u) -
      principalPrimeDiagonal R W Y y i| ≤
      sliceDiagonalConstant k * logScale R ^ (k + 1) * Real.sqrt (1 / (D : ℝ)) := by
  let L := logScale R
  let s := Real.sqrt (1 / (D : ℝ))
  let C := (∑' n : ℕ, squareWeight 4 n) * (∑' n : ℕ, squareWeight 2 n)
  let A := offSliceConstant k
  let H := primeDualConstant k
  have hL : 0 ≤ L := le_trans (by norm_num) (logScale_ge_one R)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
    exact (div_le_one (by linarith)).2 hD'
  have hC : 0 ≤ C := mul_nonneg (tsum_nonneg (squareWeight_nonneg 4))
    (tsum_nonneg (squareWeight_nonneg 2))
  have hA : 0 ≤ A := offSliceConstant_nonneg k
  have hH : 0 ≤ H := primeDualConstant_nonneg k
  have hBS : BSum W R ≤ C * L := BSum_le_constant_logScale W R
  have hdual : dualBudget k W R ≤ H * L := dualBudget_le_log k W R
  have hoff : offBudget k W D R ≤ A * L * s := offBudget_le_log_sqrt hD
  have hdual0 := dualBudget_nonneg k W R
  have hoff0 := offBudget_nonneg k W D R
  have hBS0 := BSum_nonneg W R
  have hlarge : 2 * dualBudget k W R + offBudget k W D R ≤ (2 * H + A) * L := by
    have ha : A * L * s ≤ A * L := by nlinarith [mul_nonneg hA hL]
    nlinarith
  have hlarge0 : 0 ≤ 2 * dualBudget k W R + offBudget k W D R := by positivity
  have hk : 1 ≤ k := by have := i.isLt; omega
  have hexp : k + 1 = (k - 1) + 1 + 1 := by omega
  calc
    _ ≤ BSum W R ^ (k - 1) * offBudget k W D R *
        (2 * dualBudget k W R + offBudget k W D R) :=
      abs_prime_yDiagonal_sub_principal_le_budget hR Y y hY hy hW i
    _ ≤ (C * L) ^ (k - 1) * (A * L * s) * ((2 * H + A) * L) := by gcongr
    _ = _ := by
      unfold sliceDiagonalConstant
      change (C * L) ^ (k - 1) * (A * L * s) * ((2 * H + A) * L) =
        (C ^ (k - 1) * A * (2 * H + A)) * L ^ (k + 1) * s
      rw [mul_pow, hexp, pow_succ, pow_succ]
      ring

/-- For the sampled coefficient family, the summed off-slice error is
negligible on the natural growing-wheel prime scale. -/
theorem tendsto_sampled_yDiagonal_sub_principal_relative {k : ℕ}
    (R : ℕ → ℕ) (hR : ∀ᶠ X : ℕ in atTop, 1 ≤ R X)
    (F : (Fin k → ℝ) → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (i : Fin k) :
    Tendsto (fun X : ℕ =>
      |sampledPrimeDiagonal (R X) (wheel X) F i -
        principalPrimeDiagonal (R X) (wheel X) (validVectors k (R X) (wheel X))
          (sampledY (R X) F) i| /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (k + 1) * logScale (R X) ^ (k + 1)))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun X : ℕ => sliceDiagonalConstant k *
      (((wheel X : ℝ) / ((wheel X).totient : ℝ)) ^ (k + 1) *
        Real.sqrt (1 / (wheelDepth X : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_wheel_ratio_pow_mul_sqrt_inv (k + 1)).const_mul (sliceDiagonalConstant k)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [] with X
    exact div_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by
      have := logScale_ge_one (R X); linarith) _))
  · filter_upwards [hR, tendsto_wheelDepth.eventually_ge_atTop 1] with X hRX hD
    have hW : ContainsSmallPrimes (wheel X) (wheelDepth X) :=
      primorial_contains_small_primes (wheelDepth X)
    have hbound := abs_prime_yDiagonal_sub_principal_le hRX hD
      (validVectors k (R X) (wheel X)) (sampledY (R X) F) (fun _ h => h)
      (fun r hr => sampledY_abs_le_one F hF r) hW i
    have hw : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
    have hφ : (0 : ℝ) < (wheel X).totient := by
      exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
    have hL : 0 < logScale (R X) := by have := logScale_ge_one (R X); linarith
    exact normalize_bound (k + 1) hL hw hφ hbound

#print axioms abs_square_div_sub_square_div_le
#print axioms prime_yDiagonal_eq_selected
#print axioms abs_prime_yDiagonal_sub_principal_le_budget
#print axioms abs_prime_yDiagonal_sub_principal_le
#print axioms tendsto_sampled_yDiagonal_sub_principal_relative

end Maynard.PrimeSliceDiagonal

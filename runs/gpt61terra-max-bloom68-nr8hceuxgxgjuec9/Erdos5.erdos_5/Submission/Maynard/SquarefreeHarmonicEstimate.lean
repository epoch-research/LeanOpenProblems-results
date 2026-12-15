import Submission.Maynard.SquarefreeHarmonic

/-!
# Explicit one-dimensional Maynard harmonic asymptotic

The squarefree, wheel-coprime reciprocal-totient sum has leading term
`(φ(W)/W) log N`, with a uniform finite error
`O(log W + (1+log N)/D + (1+log N)/√D)`.  This is the scalar distribution
input for logarithmic-coordinate slice sums.  No multidimensional Riemann-sum
limit is asserted in this module.
-/

open Finset
open scoped BigOperators ArithmeticFunction.omega

namespace Maynard.SquarefreeHarmonicEstimate

open Maynard.CollisionBudget Maynard.TotientWeights Maynard.PrimeBWeights
open Maynard.CoprimeHarmonic Maynard.NonSquarefreeTail Maynard.SquarefreeHarmonic
open GPY.DivisorSquareTail GPY.ScaleBounds

/-- The squarefree reciprocal-totient sum is close to the ordinary
wheel-coprime reciprocal sum. -/
theorem abs_harmonicSum_sub_coprimeHarmonic_le {W D N : ℕ} (hD : 0 < D)
    (hW : ContainsSmallPrimes W D) :
    |harmonicSum W N - coprimeHarmonic W N| ≤
      (harmonic N : ℝ) *
        (1 / (D : ℝ) + Real.sqrt (∑' n : ℕ, squareWeight 4 n) *
          Real.sqrt (1 / (D : ℝ))) := by
  classical
  have hupper : harmonicSum W N ≤ coprimeHarmonic W N +
      ∑ n ∈ Finset.Icc 1 N, (auxTailAF W D * reciprocalAF) n := by
    unfold harmonicSum coprimeHarmonic
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n hn
    exact harmonicWeight_le_coprime_add_auxTail hD hW
  have hlower : coprimeHarmonic W N ≤ harmonicSum W N +
      ∑ n ∈ Finset.Icc 1 N, badSquarefreeWeight W n := by
    unfold harmonicSum coprimeHarmonic
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n hn
    exact coprimeReciprocal_le_harmonic_add_bad W n
  have haux := sum_auxTail_convolution_le (W := W) (N := N) hD
  have hbad := sum_badSquarefreeWeight_le (N := N) hD hW
  have hh0 : 0 ≤ (harmonic N : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact Finset.sum_nonneg (fun n hn => inv_nonneg.mpr (Nat.cast_nonneg n))
  have hA0 : 0 ≤ Real.sqrt (∑' n : ℕ, squareWeight 4 n) * Real.sqrt (1 / (D : ℝ)) *
      (harmonic N : ℝ) := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hh0
  have hB0 : 0 ≤ (harmonic N : ℝ) / (D : ℝ) := div_nonneg hh0 (Nat.cast_nonneg D)
  have heq : (harmonic N : ℝ) *
      (1 / (D : ℝ) + Real.sqrt (∑' n : ℕ, squareWeight 4 n) * Real.sqrt (1 / (D : ℝ))) =
      (harmonic N : ℝ) / (D : ℝ) +
        Real.sqrt (∑' n : ℕ, squareWeight 4 n) * Real.sqrt (1 / (D : ℝ)) * (harmonic N : ℝ) := by ring
  rw [heq, abs_le]
  constructor <;> linarith

/-- Explicit uniform scalar asymptotic for the squarefree reciprocal-totient
sum with a wheel containing the small primes. -/
theorem harmonicSum_sub_density_log_le {W D N : ℕ} (hWpos : 0 < W) (hD : 0 < D)
    (hW : ContainsSmallPrimes W D) :
    |harmonicSum W N - (W.totient : ℝ) / (W : ℝ) * Real.log (N : ℝ)| ≤
      5 + Real.log (W : ℝ) + logScale N *
        (1 / (D : ℝ) + Real.sqrt (∑' n : ℕ, squareWeight 4 n) *
          Real.sqrt (1 / (D : ℝ))) := by
  have hdiff := abs_harmonicSum_sub_coprimeHarmonic_le (N := N) hD hW
  have hcop := coprimeHarmonic_sub_log_le hWpos N
  have hh := harmonic_le_one_add_log N
  have hcoef0 : 0 ≤ 1 / (D : ℝ) + Real.sqrt (∑' n : ℕ, squareWeight 4 n) *
      Real.sqrt (1 / (D : ℝ)) := by positivity
  have hH := mul_le_mul_of_nonneg_right hh hcoef0
  change (harmonic N : ℝ) * _ ≤ logScale N * _ at hH
  have htri := abs_add_le (harmonicSum W N - coprimeHarmonic W N)
    (coprimeHarmonic W N - (W.totient : ℝ) / (W : ℝ) * Real.log (N : ℝ))
  have heq : harmonicSum W N - (W.totient : ℝ) / (W : ℝ) * Real.log (N : ℝ) =
      (harmonicSum W N - coprimeHarmonic W N) +
        (coprimeHarmonic W N - (W.totient : ℝ) / (W : ℝ) * Real.log (N : ℝ)) := by ring
  rw [heq]
  linarith

#print axioms abs_harmonicSum_sub_coprimeHarmonic_le
#print axioms harmonicSum_sub_density_log_le

end Maynard.SquarefreeHarmonicEstimate

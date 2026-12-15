import Submission.GPY.UnconditionalDistribution
import Submission.GPY.SiegelValueEquivalence

/-!
# The GPY small-gaps theorem: the `C = 0` case

For every positive `ε` and every `N`, there is a consecutive-prime gap at an
index `n ≥ N` whose normalization by `log n` is less than `ε`.  Equivalently,
there is a strictly increasing subsequence of indices along which the
normalized gaps converge to exactly zero.

The proof combines the unconditional Siegel value bound, the verified
Siegel--Walfisz and Bombieri--Vinogradov reductions, Gallagher averaging, and
the positive highly smoothed GPY moment.  It uses the definitions from
`Submission.Spec` but not either admitted theorem in that file.
-/

open Filter Real Set
open scoped Topology
set_option maxHeartbeats 20000000
namespace GPY.SmallGaps
open GPY.SiegelRealValue GPY.RealValueReduction GPY.UnconditionalDistribution
open GPY.CombinedSmallGaps

/-- The real-character value proposition needed by the slow contour is
proved unconditionally. -/
theorem polylogRealLValue : PolylogRealLValue :=
  polylogRealLValue_of_siegel siegelRealLValue

/-- The cofinal `C = 0` statement in the exact normalization of the spec. -/
theorem cofinal_normalized_gap_lt :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, Erdos5.normalizedGap n < ε :=
  small_gap_of_maximal_BV gpyMaxBV

/-- The same statement with the normalized gap unfolded. -/
theorem cofinal_primeGap_div_log_lt :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
      (primeGap n : ℝ) / Real.log n < ε := by
  simpa only [Erdos5.normalizedGap] using cofinal_normalized_gap_lt

/-- The limit along a strictly increasing subsequence is exactly zero. -/
theorem zero_subsequence :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 0) :=
  zero_subsequence_of_maximal_BV gpyMaxBV

#print axioms siegelRealLValue
#print axioms powerLevelBombieriVinogradov
#print axioms gpyMaxBV
#print axioms polylogRealLValue
#print axioms cofinal_normalized_gap_lt
#print axioms cofinal_primeGap_div_log_lt
#print axioms zero_subsequence
end GPY.SmallGaps

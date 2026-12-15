import Submission.Maynard.ExactResults

/-!
# An initial interval of normalized prime-gap limits

The subsequences below use the exact `Erdos5.normalizedGap` from the original
specification, with denominator `log n`. The endpoint and the quantitative
constant are positive but not explicitly evaluated. The count holds on a
cofinal set of scales, which may depend on the point and the neighborhood.
This does not settle the conjecture for all nonnegative real numbers.
-/

open Filter
open scoped Topology

namespace Erdos5

/-- Every point of some positive initial interval is a subsequential limit,
with a uniform logarithmic-power lower count on cofinal scales. -/
theorem quantitative_initial_interval_and_subsequences :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      ∀ C : ℝ, 0 ≤ C → C ≤ c →
        (∃ n : ℕ → ℕ, StrictMono n ∧
          Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
          A * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ (8692 + 2 ^ 1580 : ℕ) ≤
            (((Finset.Icc 0 N).filter (fun m => |normalizedGap m - C| < ε)).card : ℝ) :=
  Maynard.ExactResults.quantitative_initial_interval_and_subsequences

/-- The exact subsequence conclusion in the specification holds throughout
some nontrivial closed initial interval of nonnegative real numbers. -/
theorem initial_interval_subsequences :
    ∃ c : ℝ, 0 < c ∧ ∀ C ∈ Set.Icc (0 : ℝ) c,
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C) := by
  obtain ⟨c, _, hc, _, h⟩ := quantitative_initial_interval_and_subsequences
  exact ⟨c, hc, fun C hC => (h C hC.1 hC.2).1⟩

/-- Arbitrarily late gaps between consecutive primes are at most `2822`. -/
theorem cofinal_bounded_prime_gaps_2822 :
    ∀ N : ℕ, ∃ m ≥ N, primeGap m ≤ 2822 :=
  Maynard.SixthOptimizedTuple.cofinal_bounded_prime_gaps_2822

#print axioms quantitative_initial_interval_and_subsequences
#print axioms initial_interval_subsequences
#print axioms cofinal_bounded_prime_gaps_2822

end Erdos5

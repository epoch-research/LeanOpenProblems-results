import FormalConjecturesUtil
import Submission.E773.PostExtraction25
import Submission.E773.RawFinish6
import Submission.E773.PolarEndpoint
import Submission.E773.GramLaw25

/-!
# Erdős Problem 773

*References:*
- [erdosproblems.com/773](https://www.erdosproblems.com/773)
- [AlEr85] Alon, Noga and Erdős, P., *An application of graph theory to additive number theory*.
  European J. Combin. (1985), 201-203.
- [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*. Ann. Discrete Math.
  (1980), 89-115.
- [LeTh95] Lefmann, Hanno and Thiele, Torsten, *Point sets with distinct distances*. Combinatorica
  (1995), 379--408.
-/

namespace Erdos773

open Filter

/--
What is the size of the largest Sidon subset $A\subseteq\{1,2^2,\ldots,N^2\}$? Is it $N^{1-o(1)}$?
-/
theorem erdos_773 : 
    ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard
          (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
  sorry

end Erdos773

theorem Erdos773.erdos_773.disproof : ¬ (type_of% @Erdos773.erdos_773) :=
  E773.disproof_of_raw_structural_gram E773.rawLaw6 E773.Polar7.structuralLaw E773.gramLaw25

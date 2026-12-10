import FormalConjecturesUtil
import Submission.RawLawInverse773
import Submission.GeometryToLaw773
import Submission.FlatRawSequence773
import Submission.SplitFinish
import Submission.DyadicDrop773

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

theorem Erdos773.erdos_773.disproof : ¬ (type_of% @Erdos773.erdos_773) := by
  have hi : Erdos773.Terminal.Inverse Erdos773.ActualLaw.Q :=
    Erdos773.MatchBudgetLaw.thresholds (M := Erdos773.FlatScale.M)
      (H := fun k => Erdos773.FlatScale.M k ^ 998) Erdos773.FlatScale.tendsto_N
      Erdos773.FlatScale.P Erdos773.FlatScale.S Erdos773.FlatScale.V 2
      Erdos773.FlatRawSequence.raw
      (Erdos773.MatchBudgetLaw.rayRule_subseq Erdos773.FlatScale.tendsto_M)
  have hp : Erdos773.Terminal.StructuredPositive Erdos773.ActualLaw.Q :=
    Erdos773.SplitComparison.finish_default
      (Erdos773.TrueFour.actual (by norm_num) (by norm_num))
  exact Erdos773.ActualLaw.reduction hi hp

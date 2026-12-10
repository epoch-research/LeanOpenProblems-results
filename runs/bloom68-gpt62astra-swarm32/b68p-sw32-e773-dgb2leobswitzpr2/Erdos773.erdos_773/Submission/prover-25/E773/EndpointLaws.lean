import Submission.E773.Telescope
import Submission.E773.PrimeGeometry
import Submission.E773.PrimeShell
import Submission.E773.Supply
import Submission.E773.Greedy
import Submission.E773.SidonEndpoint

/-! The hybrid and Gram laws rule out the eventual lower bound for Sidon subsets of squares. -/

namespace E773

theorem not_eventual_of_hybrid_gram (hybrid : HybridLaw) (gram : GramLaw) :
    ¬ (∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ)) :=
  disproof_of_density (telescope hybrid gram greedyLaw) supplyLaw

end E773

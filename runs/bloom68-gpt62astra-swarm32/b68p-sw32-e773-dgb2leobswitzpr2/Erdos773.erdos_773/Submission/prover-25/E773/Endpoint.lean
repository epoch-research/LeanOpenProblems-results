import Submission.E773.EndpointLaws

/-! # A conditional disproof of the eventual Sidon bound for squares -/

namespace E773

open Filter

/-- The hybrid estimate and the Gram lower bound suffice: the greedy approximation,
prime supply and Sidon upper bound are supplied by the imported theorems. -/
theorem disproof_of_hybrid_gram (h : HybridLaw) (g : GramLaw) :
    ¬ (∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard
          (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ)) :=
  not_eventual_of_hybrid_gram h g

end E773

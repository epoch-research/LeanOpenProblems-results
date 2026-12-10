import Submission.E773.BranchEndpoint14
import Submission.E773.Endpoint

/-! # From the raw, structural and Gram laws to the negation of the eventual Sidon bound -/

namespace E773

open Filter

/-- Compose the physical branch adapter with the hybrid/Gram endpoint. -/
theorem disproof_of_raw_structural_gram (r : RawLaw) (s : StructuralLaw) (g : GramLaw) :
    ¬ (∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard
          (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ)) :=
  disproof_of_hybrid_gram (hybridLaw_of_raw_structural r s) g

end E773

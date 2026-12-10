import Submission.ApexAssembly
import Submission.ApexUpper

/-! # The transfer law consumed by the realization assembly

The hypothesis is exactly the heavy exclusion for finite properly colored bases.
The regular/light estimate is supplied by `apex_upper_of_heavy`.
-/

open SimpleGraph
namespace Erdos571

/-- Turn the uniform heavy exclusion into the transfer law of `ApexAssembly`. -/
theorem apexTransferLaw_of_heavyLaw
    (heavy : ∀ {W : Type} [Finite W] (B : SimpleGraph W) (c : W → Bool),
      (∀ {u v}, B.Adj u v → c u ≠ c v) → ∀ j K : ℕ, 1 ≤ K →
        ApexPaths.HeavyLaw (apexGraph B c j) j K) : ApexTransferLaw := by
  intro W _ B c hB hc j hj x hx hx' hb
  exact apex_upper_of_heavy B c hB hc j hj x hx hx' hb (heavy B c hc j)

end Erdos571

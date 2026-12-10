import Submission.BalancedRootedLower
import Submission.FrameworkBase11
import Submission.AnchoredUpper21

/-! # Rational Turán exponents for a single finite bipartite graph -/

namespace Erdos571

open Filter SimpleGraph Asymptotics

/-- Every rational exponent in `[1,2)` is attained by a finite bipartite graph. -/
theorem rational_turan_exponents :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) :=
  RealizationFramework11.rational_exponents_of_balanced_transfer
    RealizationFramework11.RootedBipartiteData.hasLower
    (FrameworkStep17.step_of_anchoredUpper anchoredUpper21)

end Erdos571

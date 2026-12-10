import Submission.BaseScheme
import Submission.SchemeStep
import Submission.LowerBridge

namespace Erdos571.Rooted
open SimpleGraph Filter Asymptotics

/-- Iterate the matched two-apex path lift and apply the rooted-power lower bound. -/
theorem realize_all (liftBound : LiftInput) (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  obtain ⟨a, b, ha, hab, heq, hs⟩ := rational_scheme base_scheme (scheme_step_of liftBound) α h₁ h₂
  rw [heq]
  exact realize_scheme ha hab hs

end Erdos571.Rooted

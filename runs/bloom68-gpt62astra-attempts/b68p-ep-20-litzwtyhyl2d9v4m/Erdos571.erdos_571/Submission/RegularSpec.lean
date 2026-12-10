import Submission.Pattern

/-! Interface for reduction to almost regular host graphs. -/
namespace E571
open SimpleGraph

def RegularForcing {W : Type} (H : SimpleGraph W) (z : ℝ) : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      0 < Fintype.card V → C * (Fintype.card V : ℝ)^z ≤ d →
      (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → H ⊑ G

end E571

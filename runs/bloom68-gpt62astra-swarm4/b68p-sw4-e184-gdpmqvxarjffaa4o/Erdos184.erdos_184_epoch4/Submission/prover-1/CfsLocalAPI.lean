import Submission.PathFamily
import Submission.Retirement

/-! Local and global contracts for the near-all estimate. -/
namespace EGApprox
open SimpleGraph Finset Erdos184
universe u
open scoped Classical in
def LocalNearAll : Prop := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ),
  1000 ≤ k → Fintype.card V ≤ k^100 → Expands G Finset.univ (8*k^95) →
  ∃ P : SimpleGraph V, P ≤ G ∧ CostLE P (Fintype.card V) ∧
    (G \ P).edgeFinset.card ≤ k^76 * Fintype.card V
open scoped Classical in
def GlobalNearAll (c e : ℕ) : Prop := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ),
  1 ≤ k → Fintype.card V ≤ k^100 → ∃ P : SimpleGraph V, P ≤ G ∧ CostLE P (c * Fintype.card V) ∧
    (G \ P).edgeFinset.card ≤ e*k^99*Fintype.card V
end EGApprox

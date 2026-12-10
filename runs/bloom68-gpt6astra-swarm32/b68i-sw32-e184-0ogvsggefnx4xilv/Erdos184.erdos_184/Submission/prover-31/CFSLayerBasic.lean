import FormalConjecturesUtil

/-!
# Finite layer certificates for robust CFS reservoir routing

The certificate records only ordinary graph neighbors and a decreasing natural rank.
It is independent of the eventual sampled reservoir and of any deleted vertices or edges.
-/

namespace CFS

open scoped Classical
open SimpleGraph

variable {V : Type*} [Fintype V]

/-- Neighbors strictly earlier in a specified rank. -/
noncomputable def predecessors (G : SimpleGraph V) (rank : V → ℕ) (v : V) : Finset V :=
  Finset.univ.filter (fun w ↦ G.Adj v w ∧ rank w < rank v)

@[simp] theorem mem_predecessors (G : SimpleGraph V) (rank : V → ℕ) (v w : V) :
    w ∈ predecessors G rank v ↔ G.Adj v w ∧ rank w < rank v := by
  simp [predecessors]

/-- An edge-expansion lower bound on every side of size at most half the order. -/
def CutExpansion (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
    s * X.card ≤ (G.interedges X Xᶜ).card

/-- A root-based layering. Rank-one vertices can go straight to the root; later
vertices have at least `Q` earlier neighbors. All ranks are at most `L`. -/
structure Layering (G : SimpleGraph V) (root : V) (L Q : ℕ) where
  rank : V → ℕ
  rank_root : rank root = 0
  eq_root_of_rank_zero : ∀ v, rank v = 0 → v = root
  rank_le : ∀ v, rank v ≤ L
  adj_root_of_rank_one : ∀ v, rank v = 1 → G.Adj v root
  pred_card_ge : ∀ v, 2 ≤ rank v → Q ≤ (predecessors G rank v).card

end CFS

import FormalConjecturesUtil

/-!
# Local coloring and walk bounds

These predicates relate edge-deletion budgets on finite sets of vertices to
parity tests on closed walks in the whole graph.
-/

open SimpleGraph

namespace Erdos74.Aux

variable {V : Type*}

/-- Every closed walk of length at most `L` has even length. -/
def ShortEven (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (x : V) (p : G.Walk x x), p.length ≤ L → Even p.length

/-- The radius `r` neighborhood of a finite set of centers, described by walks. -/
def Near (G : SimpleGraph V) (S : Finset V) (r : ℕ) (v : V) : Prop :=
  ∃ x ∈ S, ∃ p : G.Walk v x, p.length ≤ r

/-- Properly color all edges with both endpoints satisfying `P`. -/
def GoodOn (G : SimpleGraph V) (P : V → Prop) (c : V → Fin 2) : Prop :=
  ∀ ⦃x y⦄, P x → P y → G.Adj x y → c x ≠ c y

/-- Every set of at most `N` vertices is 2-colorable after at most `k` edge deletions. -/
def LocalBudget (G : SimpleGraph V) (N k : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ N → ∃ D : Finset (Sym2 V), D.card ≤ k ∧
    ∃ c : V → Fin 2, GoodOn (G.deleteEdges (↑D : Set _)) (· ∈ S) c

end Erdos74.Aux

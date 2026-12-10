import FormalConjecturesUtil

open Filter SimpleGraph
open scoped Classical

universe u

namespace Erdos184Audit

variable {V : Type u} {G : SimpleGraph V}

/-- An ordinary graph-theoretic piece, without isolated vertices added to an edge. -/
def OrdinaryPiece (H : G.Subgraph) : Prop :=
  (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.toSubgraph = H) ∨
  (∃ (a b : V) (h : G.Adj a b), G.subgraphOfAdj h = H)

/-- A partition in the literal sense: each ambient edge has exactly one owner. -/
def ExactCover (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  ∀ e ∈ G.edgeSet, ∃! H : G.Subgraph, H ∈ D ∧ e ∈ H.edgeSet

/-- An elementary reformulation of the definition from the project. -/
theorem decomposition_iff_exactCover (G : SimpleGraph V) (D : Finset G.Subgraph) :
    IsDecomposition G D ↔ ExactCover G D := by
  constructor
  · rintro ⟨hdis, hcov⟩ e he
    obtain ⟨H, hH, heH⟩ := Set.mem_iUnion₂.mp (hcov.symm ▸ he)
    refine ⟨H, ⟨hH, heH⟩, ?_⟩
    rintro K ⟨hK, heK⟩
    by_contra hne
    exact Set.disjoint_left.mp (hdis hK hH hne) heK heH
  · intro h
    refine ⟨?_, Set.Subset.antisymm ?_ ?_⟩
    · intro H hH K hK hne
      apply Set.disjoint_left.mpr
      intro e heH heK
      exact hne ((h _ (H.edgeSet_subset heH)).unique ⟨hH, heH⟩ ⟨hK, heK⟩)
    · intro e he
      obtain ⟨H, _, heH⟩ := Set.mem_iUnion₂.mp he
      exact H.edgeSet_subset heH
    · intro e he
      obtain ⟨H, hH, heH⟩ := (h e he).exists
      exact Set.mem_iUnion₂.mpr ⟨H, hH, heH⟩

/-- Ordinary decomposition with at most `k` pieces. -/
def OrdinaryAt (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, OrdinaryPiece H) ∧ ExactCover G D ∧ D.card ≤ k

def Ordinary : Prop := ∃ K : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
  OrdinaryAt G (K * Fintype.card V)

end Erdos184Audit

import FormalConjecturesUtil

open SimpleGraph
open scoped Classical

namespace EG

universe u v

/-- A path in the complete graph, for use across edge deletions. -/
structure OpPath (V : Type u) where
  start : V
  stop : V
  walk : (⊤ : SimpleGraph V).Walk start stop
  isPath : walk.IsPath

/-- Edge sets are either singletons or exactly the edges of a simple cycle. -/
def GoodPacket {V : Type u} (E : Finset (Sym2 V)) : Prop :=
  E.card = 1 ∨ ∃ (v : V) (p : (⊤ : SimpleGraph V).Walk v v), p.IsCycle ∧ p.edges.toFinset = E

/-- An edge-disjoint packing of valid packets, not necessarily spanning all edges. -/
def IsPacking {V : Type u} (G : SimpleGraph V) (P : Finset (Finset (Sym2 V))) : Prop :=
  (∀ E ∈ P, GoodPacket E ∧ (E : Set (Sym2 V)) ⊆ G.edgeSet) ∧
    Set.PairwiseDisjoint (P : Set (Finset (Sym2 V))) id

/-- Union of the packed edge sets. -/
noncomputable def packed {V : Type u} (P : Finset (Finset (Sym2 V))) : Finset (Sym2 V) :=
  P.biUnion id

/-- The local combinatorial input on a graph with a positive fraction of high-degree vertices. -/
def LocalElim (C threshold : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (F : Finset V)
    (_ : threshold ≤ Fintype.card V) (_ : Fintype.card V ≤ 4 * F.card)
    (_ : ∀ x ∈ F, (Fintype.card V : ℝ) ^ (995 / 1000 : ℝ) ≤ G.degree x),
    ∃ (S : Finset V) (P : Finset (Finset (Sym2 V))),
      S ⊆ F ∧ Fintype.card V ≤ C * S.card ∧ P.card ≤ C * Fintype.card V ∧
      IsPacking G P ∧ ∀ x ∈ S, ∀ y, G.Adj x y → s(x, y) ∈ packed P

end EG

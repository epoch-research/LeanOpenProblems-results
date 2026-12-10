import FormalConjecturesUtil

/-! Edge-set presentation of the minimum cycle/edge partition size. -/
namespace EG184
open SimpleGraph
open scoped Classical

variable {V : Type*}

/-- A singleton edge or the set of edges traversed by a simple cycle. -/
def Piece (s : Finset (Sym2 V)) : Prop :=
  s.card = 1 ∨ ∃ (x : V) (p : (⊤ : SimpleGraph V).Walk x x), p.IsCycle ∧ p.edges.toFinset = s

/-- Edge-families that form disjoint cycle/edge partitions. -/
def Parts [Fintype V] (G : SimpleGraph V) (D : Finset (Finset (Sym2 V))) : Prop :=
  (∀ s ∈ D, Piece s) ∧ (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.biUnion id = G.edgeFinset

noncomputable def cost [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ D, Parts G D ∧ D.card = n}
end EG184

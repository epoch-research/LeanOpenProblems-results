import FormalConjecturesUtil

/-! Finite cut bounds used in the counterexample to Problem 74. -/
namespace Erdos74Finite
open SimpleGraph
universe u
variable {V : Type u}

noncomputable def badEdges [Finite V] (G : SimpleGraph V) (c : V → Bool) : Finset (Sym2 V) := by
  classical
  exact (Set.toFinite (G.edgeSet ∩ {e | (e.map c).IsDiag})).toFinset

def Cuts [Finite V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Bool, (badEdges G c).card ≤ k

def Rooted (G : SimpleGraph V) (S : Finset V) (h : ℕ) : Prop :=
  ∀ v, ∃ r ∈ S, ∃ w : G.Walk v r, w.length ≤ h

def RootedBy (G : SimpleGraph V) (p h : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ p ∧ Rooted G S h

def Levelled (G : SimpleGraph V) (level : V → ℕ) : Prop :=
  ∀ ⦃v w⦄, G.Adj v w →
    (level v = level w ∧ level v ≤ 1) ∨ level v + 1 = level w ∨ level w + 1 = level v

abbrev initialGraph (G : SimpleGraph V) (level : V → ℕ) (r : ℕ) :
    SimpleGraph {v // level v ≤ r} :=
  G.induce {v | level v ≤ r}

end Erdos74Finite

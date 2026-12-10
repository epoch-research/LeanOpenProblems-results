import FormalConjecturesUtil

/-!
# Finite neighborhoods and edge deletion witnesses

The argument works on finite sets of vertices in a fixed ambient graph. We
record a bipartite coloring after deletion as a Boolean function on the ambient
vertex type, whose values outside the specified finite set do not matter.
-/

open SimpleGraph

namespace E74

variable {V : Type*} {α : Type*}

/-- A coloring is proper on the edges with both ends in `W`. -/
def ProperOn (G : SimpleGraph V) (W : Finset V) (c : V → α) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → G.Adj x y → c x ≠ c y

/-- A specified collection of edge deletions suffices on `W`. -/
def Patch (G : SimpleGraph V) (W : Finset V) (E : Finset (Sym2 V)) : Prop :=
  ∃ c : V → Bool, ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → G.Adj x y → s(x,y) ∉ E → c x ≠ c y

/-- Some collection of at most `k` edge deletions suffices on `W`. -/
def Repair (G : SimpleGraph V) (W : Finset V) (k : ℕ) : Prop :=
  ∃ E : Finset (Sym2 V), E.card ≤ k ∧ Patch G W E

noncomputable def grow [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical exact Finset.univ.filter (fun x => x ∈ S ∨ ∃ y ∈ S, G.Adj y x)

/-- Closed graph neighborhood of radius `r` about a set of vertices. -/
noncomputable def ball [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ → Finset V
  | 0 => S
  | r+1 => grow G (ball G S r)

end E74

import FormalConjecturesUtil

/-! # Local repairs, short closed walks, and bounded walks in a graph -/

namespace Erdos74Proof

open SimpleGraph

variable {V : Type*}

/-- A repair of the edges on a finite set, with a two-coloring on those vertices. -/
def LocalRepair (G : SimpleGraph V) (s : Finset V) (k : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V), F.card ≤ k ∧ ∃ c : V → Fin 2,
    ∀ ⦃x y⦄, x ∈ s → y ∈ s → (G.deleteEdges (F : Set (Sym2 V))).Adj x y → c x ≠ c y

/-- Evenness of all closed walks up to a given length. -/
def ShortEven (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (x : V) (p : G.Walk x x), p.length ≤ L → Even p.length

/-- Distance bounded above by `r`, in the sense of an actual walk. -/
def Near (G : SimpleGraph V) (r : ℕ) (a x : V) : Prop :=
  ∃ p : G.Walk a x, p.length ≤ r

end Erdos74Proof

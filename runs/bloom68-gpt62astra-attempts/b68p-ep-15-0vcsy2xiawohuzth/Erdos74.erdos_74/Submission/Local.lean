import FormalConjecturesUtil

/-! Basic predicates for local two-colorings and repairs. -/

namespace E74

variable {V : Type*}

/-- All closed walks up to the specified length have even length. -/
def ShortEven (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.length ≤ L → Even p.length

/-- The union of radius `r` neighborhoods of the given centers, using walks of length at most `r`. -/
def Near (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Set V :=
  {v | ∃ a ∈ S, ∃ p : G.Walk a v, p.length ≤ r}

/-- A proper two-coloring on a specified set; no constraint is imposed off the set. -/
def BipOn (G : SimpleGraph V) (s : Set V) : Prop :=
  ∃ c : V → Fin 2, ∀ ⦃x y : V⦄, x ∈ s → y ∈ s → G.Adj x y → c x ≠ c y

/-- Each small vertex set can be repaired using a bounded number of edges. -/
def LocalRepair (G : SimpleGraph V) (k B : ℕ) : Prop :=
  ∀ t : Finset V, t.card ≤ B → ∃ E : Finset (Sym2 V), E.card ≤ k ∧
    BipOn (G.deleteEdges (E : Set (Sym2 V))) (t : Set V)

end E74

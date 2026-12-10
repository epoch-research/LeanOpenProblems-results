import FormalConjecturesUtil

/-! Auxiliary notions for the finite-witness and layering arguments. -/

namespace E74

variable {V : Type*}

/-- On these vertices there is a bipartization using at most `k` ambient edges. -/
def localBudget (G : SimpleGraph V) (U : Finset V) (k : ℕ) : Prop :=
  ∃ T : Finset (Sym2 V), T.card ≤ k ∧
    ((G.deleteEdges (T : Set (Sym2 V))).induce (U : Set V)).Colorable 2

/-- Every closed walk up to the specified length has even length. -/
def shortEven (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (x : V) (p : G.Walk x x), p.length ≤ L → Even p.length

/-- Union of the closed radius-`r` balls centered at the vertices of `S`. -/
def near (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Set V :=
  {v | ∃ s ∈ S, ∃ p : G.Walk s v, p.length ≤ r}

end E74

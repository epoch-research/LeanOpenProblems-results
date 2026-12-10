import FormalConjecturesUtil

/-! Shared definitions for the finite obstruction and bicoloring arguments. -/

open SimpleGraph

namespace E74

variable {V : Type*}

/-- A bicoloring with all monochromatic edges in a list of at most `k` exceptions. -/
def Good (G : SimpleGraph V) (D : Set V) (k : ℕ) : Prop :=
  ∃ (c : V → Fin 2) (E : Finset (Sym2 V)), E.card ≤ k ∧
    ∀ ⦃x y : V⦄, x ∈ D → y ∈ D → G.Adj x y → c x = c y → s(x,y) ∈ E

/-- Closed `r`-neighborhood of a vertex set. -/
def Near (G : SimpleGraph V) (r : ℕ) (B : Finset V) : Set V :=
  {x | ∃ b ∈ B, ∃ p : G.Walk x b, p.length ≤ r}

end E74

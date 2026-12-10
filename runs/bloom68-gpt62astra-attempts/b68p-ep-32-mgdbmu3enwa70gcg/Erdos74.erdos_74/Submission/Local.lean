import FormalConjecturesUtil

/-! Two-colorings on a subset, and bounded walk neighborhoods. -/

namespace E74

open SimpleGraph

variable {V : Type*}

/-- The coloring is defined everywhere, but is only constrained on `W`. -/
def BicolOn (G : SimpleGraph V) (W : Set V) : Prop :=
  ∃ c : V → Fin 2, ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → G.Adj x y → c x ≠ c y

lemma BicolOn.mono {G H : SimpleGraph V} {A B : Set V} (h : BicolOn G A)
    (hGH : H ≤ G) (hBA : B ⊆ A) : BicolOn H B := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun _ _ hx hy hxy => hc (hBA hx) (hBA hy) (hGH hxy)⟩

/-- Every induced subgraph with at most `R` vertices admits a bicoloring. -/
def SmallGood (G : SimpleGraph V) (R : ℕ) : Prop :=
  ∀ W : Finset V, W.card ≤ R → BicolOn G (W : Set V)

/-- The vertices at walk-distance at most `r` from `S`. -/
def near (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Set V :=
  {x | ∃ a ∈ S, ∃ p : G.Walk x a, p.length ≤ r}

end E74

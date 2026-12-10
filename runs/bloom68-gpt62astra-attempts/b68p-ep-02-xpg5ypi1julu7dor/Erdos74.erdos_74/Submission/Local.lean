import FormalConjecturesUtil
/-! Shared predicates for local two-colorings and graph neighborhoods. -/

open SimpleGraph

namespace Erdos74Aux

variable {V : Type*}

/-- Two-colorability tested only on the edges with both ends in `S`. -/
def BipOn (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ c : V → Fin 2, ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → G.Adj x y → c x ≠ c y

lemma BipOn.mono {G : SimpleGraph V} {A B : Set V} (h : BipOn G B) (hAB : A ⊆ B) :
    BipOn G A := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun {_ _} hx hy ha ↦ hc (hAB hx) (hAB hy) ha⟩

/-- Every set of at most `l` vertices is bipartite. -/
def SmallBip (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∀ X : Finset V, X.card ≤ l → BipOn G (X : Set V)

/-- The vertex `v` is within `r` steps of some seed in `S`. -/
def Near (G : SimpleGraph V) (S : Finset V) (r : ℕ) (v : V) : Prop :=
  ∃ x ∈ S, ∃ p : G.Walk v x, p.length ≤ r

end Erdos74Aux

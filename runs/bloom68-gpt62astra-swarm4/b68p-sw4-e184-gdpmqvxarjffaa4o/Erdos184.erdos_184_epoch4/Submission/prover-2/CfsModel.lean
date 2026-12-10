import FormalConjecturesUtil

open SimpleGraph
namespace EGApprox
variable {V : Type*}
open scoped Classical in
noncomputable def edgesBetween (G : SimpleGraph V) (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter fun p ↦ G.Adj p.1 p.2).card

open scoped Classical in
/-- Expansion by `s` edges per vertex inside `W`. -/
def Expands (G : SimpleGraph V) (W : Finset V) (s : ℕ) : Prop :=
  ∀ A ⊆ W, s * min A.card (W \ A).card ≤ edgesBetween G A (W \ A)

open scoped Classical in
/-- A level for each vertex, depending on the two terminals. There are many strict-predecessor
neighbors for every vertex above level one. Edges to root form the level-one exception.
Second terminal always at level ≥ 2 (even if adjacent to root). -/
def Layered (G : SimpleGraph V) (W : Finset V) (depth richness : ℕ) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ lv : V → ℕ,
    lv x = 0 ∧ 2 ≤ lv y ∧ (∀ v ∈ W, lv v ≤ depth) ∧
    (∀ v ∈ W, lv v ≤ 1 → v = x ∨ G.Adj x v) ∧
    (∀ v ∈ W, 1 < lv v → richness ≤
      (W.filter (fun u ↦ G.Adj v u ∧ 0 < lv u ∧ lv u < lv v)).card)
end EGApprox

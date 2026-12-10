import FormalConjecturesUtil

/-! # Budget restrictions and compactness for graph colorings -/

open SimpleGraph

namespace E74

variable {V : Type*}

/-- The local budget expressed directly in terms of monochromatic edges. -/
def LocallyNear (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ S : Finset V, ∃ D : Finset (Sym2 V), D.card ≤ f S.card ∧
    ∃ q : V → Bool, ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → G.Adj x y → q x = q y → s(x,y) ∈ D

/-- Compactness for proper colorings, by the Rado selection principle. -/
theorem colorable_compact (G : SimpleGraph V) (k : ℕ)
    (h : ∀ S : Finset V, (G.induce (S : Set V)).Colorable k) : G.Colorable k := by
  classical
  let c (S : Finset V) := (h S).some
  obtain ⟨q, hq⟩ := Finset.rado_selection_subtype (β := fun _ : V ↦ Fin k) (fun S x ↦ c S x)
  refine ⟨Coloring.mk q ?_⟩
  intro x y hxy
  obtain ⟨S, hS, hc⟩ := hq {x,y}
  have ex : x ∈ ({x,y} : Finset V) := by simp
  have ey : y ∈ ({x,y} : Finset V) := by simp
  rw [hc ⟨x, ex⟩, hc ⟨y, ey⟩]
  exact (c S).valid hxy

end E74

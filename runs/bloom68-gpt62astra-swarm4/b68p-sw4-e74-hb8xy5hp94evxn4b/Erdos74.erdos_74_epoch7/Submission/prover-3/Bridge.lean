import FormalConjecturesUtil

/-! # Compactness for graph colorings -/

open SimpleGraph

namespace E74

variable {V : Type*}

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

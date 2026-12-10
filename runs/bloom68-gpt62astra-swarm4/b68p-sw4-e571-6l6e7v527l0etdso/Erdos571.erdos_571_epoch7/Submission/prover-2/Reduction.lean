import FormalConjecturesUtil

/-! # Relabel a finite witness

The constructions need not initially use vertex types of the form `Fin q`.
-/

open SimpleGraph Filter Asymptotics
open scoped Finset

namespace Erdos571

/-- A rational exponent witnessed by one finite bipartite forbidden graph. -/
def Realized (α : ℚ) : Prop := ∃ q : ℕ, ∃ G : SimpleGraph (Fin q),
  G.IsBipartite ∧ IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ))
    (fun n : ℕ ↦ (n : ℝ) ^ (α : ℝ))

theorem realized_of_graph {α : ℚ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hB : G.IsBipartite) (h : IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (α : ℝ))) : Realized α := by
  classical
  let e := Iso.map (Fintype.equivFin V) G
  refine ⟨_, _, Colorable.of_hom e.symm.toHom hB, ?_⟩
  simpa only [← extremalNumber_congr_right e] using h

end Erdos571

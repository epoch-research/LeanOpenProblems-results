import Submission.Incidence

/-! # Incidence presentations of finite bipartite graphs -/

namespace Erdos571

open SimpleGraph

universe u

variable {V : Type u} [Finite V] (G : SimpleGraph V)

/-- Every finite bipartite graph is the incidence graph of a relation, up to isomorphism. -/
theorem exists_iso_incidence_of_isBipartite (hG : G.IsBipartite) :
    ∃ X Y : Type u, ∃ _ : Fintype X, ∃ _ : Fintype Y, ∃ R : X → Y → Prop,
      Nonempty (G ≃g incidenceGraph R) := by
  classical
  obtain ⟨s, t, h⟩ := hG.exists_isBipartiteWith
  -- Use the complement rather than `t` to include all isolated vertices.
  let R (x : s) (y : (sᶜ : Set V)) := G.Adj x y
  refine ⟨s, (sᶜ : Set V), Fintype.ofFinite _, Fintype.ofFinite _, R, ⟨Iso.symm ?_⟩⟩
  refine ⟨Equiv.Set.sumCompl s, ?_⟩
  rintro (x | y) (x' | y')
  · exact iff_false_intro fun ha ↦
      Set.disjoint_left.mp h.disjoint x'.2 (h.mem_of_mem_adj x.2 ha)
  · rfl
  · exact G.adj_comm _ _
  · refine iff_false_intro fun ha ↦ ?_
    rcases h.mem_of_adj ha with ⟨hy, _⟩ | ⟨_, hy'⟩
    · exact y.2 hy
    · exact y'.2 hy'

/-- In the presence of an edge, both sides of the incidence presentation are nonempty.
No connectedness hypothesis is needed. -/
theorem exists_iso_incidence_of_isBipartite_of_exists_adj (hG : G.IsBipartite)
    (hedge : ∃ u v, G.Adj u v) :
    ∃ X Y : Type u, ∃ _ : Fintype X, ∃ _ : Fintype Y, ∃ R : X → Y → Prop,
      Nonempty X ∧ Nonempty Y ∧ Nonempty (G ≃g incidenceGraph R) := by
  obtain ⟨X, Y, fX, fY, R, ⟨e⟩⟩ := exists_iso_incidence_of_isBipartite G hG
  obtain ⟨u, v, huv⟩ := hedge
  have sides : ∀ {a b}, (incidenceGraph R).Adj a b → Nonempty X ∧ Nonempty Y := by
    rintro (x | y) (x' | y') hab
    · exact hab.elim
    · exact ⟨⟨x⟩, ⟨y'⟩⟩
    · exact ⟨⟨x'⟩, ⟨y⟩⟩
    · exact hab.elim
  obtain ⟨hneX, hneY⟩ := sides (e.map_adj_iff.mpr huv)
  exact ⟨X, Y, fX, fY, R, hneX, hneY, ⟨e⟩⟩

end Erdos571

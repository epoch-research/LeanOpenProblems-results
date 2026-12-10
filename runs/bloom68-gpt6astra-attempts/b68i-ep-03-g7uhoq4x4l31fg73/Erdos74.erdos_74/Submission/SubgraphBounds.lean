import Submission.Counterexample

/-!
# Finiteness and elementary bounds for subgraph edge deletions
-/

namespace Erdos74Counterexample

open SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- A finite vertex set bounds the edge set by the image of its square. -/
theorem subgraph_edges_finite_and_bound (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  let f : V × V → Sym2 V := fun p => s(p.1,p.2)
  have hsub : A.edgeSet ⊆ f '' (A.verts ×ˢ A.verts) := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf v w =>
      have hadj : A.Adj v w := he
      exact ⟨(v,w), ⟨hadj.fst_mem, hadj.snd_mem⟩, rfl⟩
  have himg : (f '' (A.verts ×ˢ A.verts)).Finite := (hA.prod hA).image f
  refine ⟨himg.subset hsub, ?_⟩
  calc
    A.edgeSet.ncard ≤ (f '' (A.verts ×ˢ A.verts)).ncard := Set.ncard_le_ncard hsub himg
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hA.prod hA)
    _ = A.verts.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

/-- Deleting the entire edge set leaves a bipartite graph, with the same vertices. -/
theorem subgraph_colorable_delete_all (A : G.Subgraph) :
    (A.deleteEdges A.edgeSet).coe.Colorable 2 := by
  refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro v w h
  exact False.elim (h.2 h.1)

end Erdos74Counterexample

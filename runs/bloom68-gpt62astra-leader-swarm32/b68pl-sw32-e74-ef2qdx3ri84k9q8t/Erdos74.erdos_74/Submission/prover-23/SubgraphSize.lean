import FormalConjecturesUtil
/-! # Edge cardinalities of subgraphs with finite vertex sets -/

namespace Erdos74

open SimpleGraph

/-- All edges of a subgraph with finitely many vertices belong to the symmetric
square of its vertex finset. -/
theorem subgraph_edgeSet_bound {V : Type*} {G : SimpleGraph V} (A : G.Subgraph)
    (h : A.verts.Finite) : A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ (A.verts.ncard + 1).choose 2 := by
  classical
  have hincl : A.edgeSet ⊆ (h.toFinset.sym2 : Set (Sym2 V)) := by
    intro e he
    exact Finset.mem_sym2_iff.mpr (fun x hx => h.mem_toFinset.mpr (Subgraph.mem_verts_of_mem_edge he hx))
  refine ⟨h.toFinset.sym2.finite_toSet.subset hincl, ?_⟩
  calc
    A.edgeSet.ncard ≤ (h.toFinset.sym2 : Set (Sym2 V)).ncard := Set.ncard_le_ncard hincl h.toFinset.sym2.finite_toSet
    _ = h.toFinset.sym2.card := Set.ncard_coe_finset _
    _ = _ := by rw [Finset.card_sym2, ← Set.ncard_eq_toFinset_card _ h]

end Erdos74

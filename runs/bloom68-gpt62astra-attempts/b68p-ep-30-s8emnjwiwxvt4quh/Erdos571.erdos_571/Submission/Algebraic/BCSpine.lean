import Submission.Algebraic.BCRoots
/-! # Path with rooted leaves attached according to an arbitrary map -/
namespace BC
open SimpleGraph Finset Fintype
noncomputable section
open Classical

namespace Spine
variable {r n : ℕ}

def edge (rootAt : Fin r → Fin (n+1)) : Fin n ⊕ Fin r → Sym2 (Vertex r (n+1))
  | .inl i => s(Sum.inr i.castSucc, Sum.inr i.succ)
  | .inr k => s(Sum.inl k, Sum.inr (rootAt k))

theorem edge_inj (h : Fin r → Fin (n+1)) : Function.Injective (edge h) := by
  rintro (i|k) (j|l) hij <;> simp [edge, Fin.ext_iff] at hij ⊢ <;> omega

def graph (h : Fin r → Fin (n+1)) : SimpleGraph (Vertex r (n+1)) := fromEdgeSet (Set.range (edge h))

theorem edge_mem (h : Fin r → Fin (n+1)) (j : Fin n ⊕ Fin r) : edge h j ∈ (graph h).edgeFinset := by
  rw [mem_edgeFinset, graph, edgeSet_fromEdgeSet]
  refine ⟨Set.mem_range_self _,?_⟩
  cases j <;> simp [edge, Sym2.diagSet, Fin.ext_iff]

theorem edgeFinset_eq (h : Fin r → Fin (n+1)) : (graph h).edgeFinset = univ.image (edge h) := by
  ext e
  rw [mem_image]
  constructor
  · intro he
    rw [mem_edgeFinset, graph, edgeSet_fromEdgeSet] at he
    obtain ⟨j,rfl⟩ := he.1
    exact ⟨j,mem_univ _,rfl⟩
  · rintro ⟨j,_,rfl⟩
    exact edge_mem h j

theorem edge_card (h : Fin r → Fin (n+1)) : (graph h).edgeFinset.card = n+r := by
  rw [edgeFinset_eq,card_image_of_injective _ (edge_inj _)]
  simp

theorem spine_adj (h : Fin r → Fin (n+1)) (i : Fin n) :
    (graph h).Adj (.inr i.castSucc) (.inr i.succ) := mem_edgeFinset.mp (edge_mem h (.inl i))

theorem leaf_adj (h : Fin r → Fin (n+1)) (k : Fin r) :
    (graph h).Adj (.inl k) (.inr (h k)) := mem_edgeFinset.mp (edge_mem h (.inr k))

theorem tree (h : Fin r → Fin (n+1)) : (graph h).IsTree := by
  have path (i : Fin (n+1)) : (graph h).Reachable (.inr 0) (.inr i) := by
    induction i using Fin.induction with
    | zero => exact Reachable.rfl
    | succ i ih => exact ih.trans (spine_adj h i).reachable
  have conn (v : Vertex r (n+1)) : (graph h).Reachable (.inr 0) v := by
    cases v with
    | inl k => exact (path _).trans (leaf_adj h k).symm.reachable
    | inr i => exact path i
  apply isTree_iff_connected_and_card.mpr
  refine ⟨⟨fun x y ↦ (conn x).symm.trans (conn y)⟩,?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, edge_card, Nat.card_eq_fintype_card]
  simp [Vertex]; omega

end Spine
end
end BC

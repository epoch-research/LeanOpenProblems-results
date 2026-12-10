import Submission.PeelDefs
import Submission.PathFamily

/-! # Path decomposition of the allowed edges inside a vertex set -/

namespace Erdos184Aux

open SimpleGraph

/-- Partition the edges internal to `A` that are not in `bad` into simple paths in `G`. -/
theorem exists_interiorPaths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (bad : Finset (Sym2 V)) :
    Nonempty (InteriorPaths G A bad) := by
  classical
  let liftEdge := Sym2.map (Subtype.val : A → V)
  let H : SimpleGraph A := (G.induce (A : Set V)).deleteEdges (liftEdge ⁻¹' (bad : Set _))
  let inc : H →g G := ⟨Subtype.val, fun h ↦ (deleteEdges_adj.mp h).1⟩
  obtain ⟨F⟩ := PathFamily.nonempty H
  let idx := F.ids.equivFin
  let src (i : Fin F.ids.card) : V := F.src (idx.symm i)
  let dst (i : Fin F.ids.card) : V := F.dst (idx.symm i)
  let P (i : Fin F.ids.card) : G.Walk (src i) (dst i) := (F.paths (idx.symm i)).map inc
  have edges (i) : (P i).edgeSet = liftEdge '' (F.paths (idx.symm i)).edgeSet :=
    Walk.edgeSet_map inc _
  refine ⟨{ k := F.ids.card, card_le := by simpa only [Fintype.card_coe] using F.card_le,
            src := src, dst := dst, path := P, ne := fun i h ↦ F.ne (idx.symm i) (Subtype.ext h),
            simple := fun i ↦ (F.isPath (idx.symm i)).map (f := inc) Subtype.val_injective,
            supp := ?_, disjoint := ?_, avoid := ?_, covers := ?_, load := ?_ }⟩
  · intro i x hx
    have hm : x ∈ (F.paths (idx.symm i)).support.map inc := (Walk.support_map inc _).symm ▸ hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    exact a.property
  · intro i j hij
    simp only [edges]
    exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective)
      (F.pairwise_disjoint (idx.symm.injective.ne hij))
  · intro i
    rw [edges]
    apply Set.disjoint_left.mpr
    rintro _ ⟨e, he, rfl⟩ hbad
    have heH : e ∈ H.edgeSet := (F.paths (idx.symm i)).edges_subset_edgeSet he
    simp only [H, edgeSet_deleteEdges, Set.mem_sdiff] at heH
    exact heH.2 hbad
  · intro e he heA hbad
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.mp heA
      let a : A := ⟨x, hx⟩
      let b : A := ⟨y, hy⟩
      have hab : s(a,b) ∈ H.edgeSet := H.mem_edgeSet.mpr
        (deleteEdges_adj.mpr ⟨G.mem_edgeSet.mp he, hbad⟩)
      rw [← F.iUnion_edgeSet] at hab
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hab
      refine ⟨idx j, ?_⟩
      rw [edges, idx.symm_apply_apply]
      exact ⟨s(a,b), hj, rfl⟩
  · intro x
    let load (j : F.ids) : ℕ := (if (F.src j : V) = x then 1 else 0) +
      (if (F.dst j : V) = x then 1 else 0)
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    change (∑ i, load (idx.symm i)) ≤ 5
    rw [idx.symm.sum_comp load]
    by_cases hx : x ∈ A
    · simpa only [load, Subtype.ext_iff] using F.endpoint_le ⟨x, hx⟩
    · have hn (a : A) : (a : V) ≠ x := fun h ↦ hx (h ▸ a.property)
      simp [load, hn]

end Erdos184Aux

import Submission.LocalDefs

/-!
# Joining partial packings

Sequential rounds pack the actual remainder. Within a round we also split off
an edge-subgraph and keep its unpacked edges separate from the recursive call.
-/

open SimpleGraph

universe u
namespace Weighted184.Thinning
variable {V : Type u} {G H : SimpleGraph V}

open Classical in
theorem used_union (P Q : Blocks V) : used (P ∪ Q) = used P ∪ used Q := by
  simpa only [← Finset.coe_union, Finset.set_biUnion_coe, used, id_eq] using
    Set.biUnion_union (P : Set (Set (Sym2 V))) (Q : Set (Set (Sym2 V))) id

open Classical in
theorem rest_union (G : SimpleGraph V) (P Q : Blocks V) :
    rest G (P ∪ Q) = rest (rest G P) Q := by
  rw [rest, used_union, ← deleteEdges_deleteEdges]; rfl

@[simp] theorem rest_empty (G : SimpleGraph V) : rest G ∅ = G := by
  simp [rest, used]

open Classical in
/-- Sequential union does not require the second packing to exhaust the remainder. -/
theorem append_packing {P Q : Blocks V} (hp : Packing G P) (hq : Packing (rest G P) Q) :
    Packing G (P ∪ Q) := by
  constructor
  · intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact hp.1 _ h
    · exact (hq.1 _ h).mono (G.deleteEdges_le _)
  · rw [Finset.coe_union]
    apply hp.2.union hq.2
    intro s hs t ht _
    apply Set.disjoint_left.mpr
    intro e hes het
    have he := (hq.1 _ ht).subset het
    rw [rest, edgeSet_deleteEdges] at he
    exact he.2 (Set.mem_iUnion₂.mpr ⟨s, hs, hes⟩)

open Classical in
/-- Split the ambient graph into `H` and its edge complement. The two local
remainders cover the remainder of the assembled packing. -/
theorem split_packing [Fintype V] (hle : H ≤ G) {P Q : Blocks V}
    (hp : Packing H P) (hq : Packing (G.deleteEdges H.edgeSet) Q) :
    Packing G (P ∪ Q) ∧ (rest G (P ∪ Q)).edgeFinset.card ≤
      (rest H P).edgeFinset.card + (rest (G.deleteEdges H.edgeSet) Q).edgeFinset.card := by
  have hpG : Packing G P := ⟨fun s hs => (hp.1 s hs).mono hle, hp.2⟩
  have hsub : G.deleteEdges H.edgeSet ≤ rest G P := deleteEdges_anti (used_sub hp)
  refine ⟨append_packing hpG ⟨fun s hs => (hq.1 s hs).mono hsub, hq.2⟩, ?_⟩
  apply le_trans (Finset.card_le_card (t := (rest H P).edgeFinset ∪
    (rest (G.deleteEdges H.edgeSet) Q).edgeFinset) ?_) (Finset.card_union_le ..)
  intro e he
  have h := mem_edgeFinset.mp he
  rw [rest, edgeSet_deleteEdges, used_union] at h
  by_cases heH : e ∈ H.edgeSet
  · apply Finset.mem_union_left _ (mem_edgeFinset.mpr ?_)
    rw [rest, edgeSet_deleteEdges]
    exact ⟨heH, fun hh => h.2 (Or.inl hh)⟩
  · apply Finset.mem_union_right _ (mem_edgeFinset.mpr ?_)
    rw [rest, edgeSet_deleteEdges, edgeSet_deleteEdges]
    exact ⟨⟨h.1, heH⟩, fun hh => h.2 (Or.inr hh)⟩

open Classical in
/-- Lift from the subtype supporting all edges of `H`. In particular, every
uncovered ambient edge comes from an uncovered subtype edge. -/
theorem lift_supported [Fintype V] (H : SimpleGraph V) (U : Finset V)
    (hsupp : H.support ⊆ U) {Q : Blocks ↥U} (hq : Packing (H.induce (U : Set V)) Q) :
    ∃ P : Blocks V, Packing H P ∧ P.card ≤ Q.card ∧
      (rest H P).edgeFinset.card ≤ (rest (H.induce (U : Set V)) Q).edgeFinset.card := by
  let L := H.induce (U : Set V)
  let f : L ↪g H := Embedding.induce (U : Set V)
  let P := Q.image (Set.image (Sym2.map f.toHom))
  refine ⟨P, hq.image f.toHom f.injective, Finset.card_image_le, ?_⟩
  apply le_trans (Finset.card_le_card (t := (rest L Q).edgeFinset.image (Sym2.map f.toHom)) ?_)
    Finset.card_image_le
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    obtain ⟨hxy, hnot⟩ := deleteEdges_adj.mp (mem_edgeFinset.mp he : (rest H P).Adj x y)
    let a : ↥U := ⟨x, hsupp hxy.mem_support_left⟩
    let b : ↥U := ⟨y, hsupp hxy.symm.mem_support_left⟩
    refine Finset.mem_image.mpr ⟨s(a,b), mem_edgeFinset.mpr (deleteEdges_adj.mpr ⟨hxy, ?_⟩), rfl⟩
    exact fun h => hnot (lift_mem_used f.toHom h)

end Weighted184.Thinning

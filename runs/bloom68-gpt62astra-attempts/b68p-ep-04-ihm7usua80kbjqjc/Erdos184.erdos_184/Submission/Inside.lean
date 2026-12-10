import Submission.Prep
import Submission.Itinerary
import Submission.InsideCycles
import Submission.BipEven

/-! An internal peel conditional on simultaneous routing of the complementary walks. -/

namespace EG
open SimpleGraph Finset

universe u

open scoped Classical in
/-- Cover the edges internal to the chosen terminal set by closing the
prepared paths and paying separately for single and removed edges. -/
theorem closeInside {V : Type u} [Fintype V] {G : SimpleGraph V} {W S : Finset V}
    {k : ℕ} {R : Routers G W S k} (B : Bridges R)
    (routing : ∀ {I : Type u} [Fintype I] (P : Requests B I), Nonempty (Returns G B.A P.a P.b)) :
    ∃ E : Finset (Sym2 V), inside G B.A ⊆ E ∧ E ⊆ G.edgeFinset ∧ Pack E (33 * S.card) := by
  classical
  let H := G.deleteEdges (B.removed : Set (Sym2 V))
  have leG : H ≤ G := G.deleteEdges_le _
  have residual : inside H B.A = inside G B.A \ B.removed := by
    ext e
    simp only [inside, H, edgeFinset_deleteEdges, mem_filter, mem_sdiff]
    tauto
  obtain ⟨D⟩ := prepare H B.A
  have part := D.partition.trans residual
  have singlesSub : D.singles ⊆ inside G B.A \ B.removed := by
    rw [← part]; exact subset_union_left
  have pathsSub : D.paths.biUnion Journey.edges ⊆ inside G B.A \ B.removed := by
    rw [← part]; exact subset_union_right
  have sizeA : B.A.card ≤ S.card := card_le_card (B.subT.trans R.terminals)
  -- Index by the prepared journeys themselves. Inclusion changes neither
  -- the edge list nor the support of a walk.
  let I : Type u := ↥D.paths
  let w (i : I) := i.1.walk.mapLe leG
  have wEdges (i : I) : (w i).edges.toFinset = i.1.edges := by
    simp only [w, Walk.edges_mapLe_eq_edges, Journey.edges]
  let P : Requests B I := {
    a := fun i => i.1.src
    b := fun i => i.1.dst
    walk := w
    stays := by
      intro i v hv
      exact D.stays i.1 i.2 v (by simpa only [w, Walk.support_mapLe_eq_support] using hv)
    sub := by
      intro i e he
      exact pathsSub (mem_biUnion.mpr ⟨i.1, i.2, wEdges i ▸ he⟩)
    disj := by
      intro i j hij
      rw [wEdges, wEdges]
      exact D.pathDisj i.2 j.2 (fun h => hij (Subtype.ext h))
    count := calc
      Fintype.card I = D.paths.card := Fintype.card_coe _
      _ ≤ 16 * B.A.card := D.pathsBound
      _ ≤ 16 * S.card := Nat.mul_le_mul_left _ sizeA
    demand := by
      intro v
      apply le_trans (card_le_card_of_injOn (fun i : I => i.1) ?_ Subtype.val_injective.injOn)
        (D.endBound v)
      intro i hi
      exact mem_filter.mpr ⟨i.2, (mem_filter.mp hi).2⟩ }
  obtain ⟨Q⟩ := routing P
  have hp (i : I) : (P.walk i).IsPath := (Walk.isPath_mapLe leG).mpr (D.isPath i.1 i.2)
  have ends (i : I) : P.a i ≠ P.b i := D.distinctEnds i.1 i.2
  obtain ⟨C, Cpack, Csub, Cspec⟩ := InsideConstruction.closeRequests P Q hp ends
  have internal (e : Sym2 V) (he : e ∈ inside G B.A) :
      e ∈ C ↔ e ∈ D.paths.biUnion Journey.edges := by
    rw [Cspec e he]
    change (∃ i : I, e ∈ (w i).edges.toFinset) ↔ _
    simp only [wEdges, I, Subtype.exists, exists_prop, mem_biUnion]
  -- All remaining atoms are internal edges, disjoint from the request
  -- edges by preparation and deletion, and from the returns by `notAA`.
  let F := D.singles ∪ B.removed
  have inA : F ⊆ inside G B.A := union_subset (singlesSub.trans sdiff_subset) B.remSub
  have inG : F ⊆ G.edgeFinset := inA.trans (filter_subset _ _)
  have disj : Disjoint C F := by
    apply Finset.disjoint_left.mpr
    intro e hc hf
    have he := (internal e (inA hf)).mp hc
    rcases mem_union.mp hf with hs | hr
    · exact Finset.disjoint_left.mp D.singleDisj hs he
    · exact (mem_sdiff.mp (pathsSub he)).2 hr
  refine ⟨C ∪ F, ?_, union_subset Csub inG, ?_⟩
  · intro e he
    by_cases hr : e ∈ B.removed
    · exact mem_union_right _ (mem_union_right _ hr)
    have hres : e ∈ inside G B.A \ B.removed := mem_sdiff.mpr ⟨he, hr⟩
    rw [← part] at hres
    rcases mem_union.mp hres with hs | hp
    · exact mem_union_right _ (mem_union_left _ hs)
    · exact mem_union_left _ ((internal e he).mpr hp)
  · have singlePack := Bip.singles F (fun _ he => G.not_isDiag_of_mem_edgeFinset (inG he))
    apply (Pack.union Cpack singlePack disj).mono
    have hF : F.card ≤ D.singles.card + B.removed.card := card_union_le ..
    have hs := D.singlesBound
    have hr := B.remCard
    have hi := P.count
    omega

end EG

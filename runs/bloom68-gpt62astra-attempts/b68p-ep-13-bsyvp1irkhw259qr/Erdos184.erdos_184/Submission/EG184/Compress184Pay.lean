import Submission.EG184.Compress184Task

/-! Glue the jobs to the entire residual core (including all inter-part edges)
and to only the unpaid ordinary singleton inventory. -/
open SimpleGraph
open scoped Classical
namespace EG184Work.Compress184
variable {V J : Type*} [Fintype V] [Fintype J] {G : SimpleGraph V} {H : Finset V}

private theorem packing (Z : J → G.Subgraph) (good : ∀ j, IsPiece (Z j))
    (hd : Pairwise fun i j ↦ Disjoint (Z i).edgeSet (Z j).edgeSet) :
    cost G ≤ Fintype.card J + cost (G.deleteEdges (⋃ j, (Z j).edgeSet)) := by
  classical
  let A := Finset.univ.image Z
  have hA : IsPacking A := by
    refine ⟨?_,?_⟩
    · intro S hS; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS;exact good i
    · intro P hP Q hQ hn;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hP; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hQ
      exact hd (ne_of_apply_ne Z hn)
  have union : (⋃ S ∈ A, S.edgeSet) = ⋃ j, (Z j).edgeSet := by
    ext e; simp [A]
  have h := cost_le_card_add_cost_deleteEdges hA;rw [union] at h
  exact h.trans (Nat.add_le_add_right (Finset.card_image_le.trans_eq Finset.card_univ) _)

theorem pay (P : J → Task G) (L : Finset (Sym2 V)) (D : SimpleGraph V)
    (sub : ∀ j, (P j).E ⊆ (G \ block G H).edgeFinset)
    (cov : (G \ block G H).edgeFinset ⊆ Finset.univ.biUnion (fun j ↦ (P j).E) ∪ L)
    (Z : J → G.Subgraph) (good : ∀ j, IsPiece (Z j))
    (dis : Pairwise fun i j ↦ Disjoint (Z i).edgeSet (Z j).edgeSet)
    (all : (⋃ j, (Z j).edgeSet) = (⋃ j, ((P j).E : Set (Sym2 V))) ∪ D.edgeSet) :
    cost G ≤ Fintype.card J + L.card + cost (G.induce (H : Set V) \ D.induce (H : Set V)) := by
  classical
  let R := block G H
  let W := G.deleteEdges (⋃ j, (Z j).edgeSet)
  have ord {j e} (he : e ∈ (P j).E) : e ∉ R.edgeSet := ((edgeSet_sdiff G R ▸ mem_edgeFinset.mp (sub j he)) : e ∈ G.edgeSet \ R.edgeSet).2
  have eq : W.edgeSet = G.edgeSet \ ((⋃ j, ((P j).E : Set (Sym2 V))) ∪ D.edgeSet) := by rw [←all];exact edgeSet_deleteEdges ..
  have hR : R ≤ G := fun _ _ h ↦ (block_adj.mp h).1
  have incl : R \ D ≤ W := by
    intro x y h
    change s(x,y) ∈ W.edgeSet; rw [eq];refine ⟨hR h.1,?_⟩
    rintro (h'|h'); exact (Set.mem_iUnion.mp h').elim fun j hj ↦ ord hj h.1; exact h.2 h'
  have small : (W \ (R \ D)).edgeFinset ⊆ L := by
    intro e he; have h := mem_edgeFinset.mp he
    rw [edgeSet_sdiff,edgeSet_sdiff,eq] at h
    obtain ⟨⟨hg,hnot⟩,hmiss⟩ := h
    have hd : e ∉ D.edgeSet := fun hh ↦ hnot (.inr hh)
    have hm : e ∈ (G \ R).edgeSet := (edgeSet_sdiff G R).symm ▸ ⟨hg,fun hr ↦ hmiss ⟨hr,hd⟩⟩
    rcases Finset.mem_union.mp (cov (mem_edgeFinset.mpr hm)) with ho|hl
    · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ho;exact (hnot (.inl (Set.mem_iUnion.mpr ⟨j,hj⟩))).elim
    · exact hl
  have identity : (G.induce (H : Set V) \ D.induce (H : Set V)).map (inc H) = R \ D := by
    ext x y;change (block (G \ D) H).Adj x y ↔ (block G H).Adj x y ∧ ¬D.Adj x y
    rw [block_adj,block_adj]; change ((G.Adj x y ∧ ¬D.Adj x y) ∧ _) ↔ _;tauto
  have hc := cost_map (inc H) (G.induce (H : Set V) \ D.induce (H : Set V));rw [identity] at hc
  have p := packing Z good dis
  change cost G ≤ Fintype.card J + cost W at p
  have h := Pure184.split_cost incl
  have sl := (cost_le_card_edgeFinset _).trans (Finset.card_le_card small)
  omega

end EG184Work.Compress184

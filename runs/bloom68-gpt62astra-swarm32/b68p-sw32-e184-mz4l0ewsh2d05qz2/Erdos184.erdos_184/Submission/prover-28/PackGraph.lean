import Submission.Packing

/-! # Making a small decomposable subgraph containing required edges -/
noncomputable section
namespace Erdos184Aux
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]

private def reParent {G J : SimpleGraph V} (K : G.Subgraph)
    (h : ∀ ⦃a b⦄, K.Adj a b → J.Adj a b) : J.Subgraph := {
  verts := K.verts, Adj := K.Adj, symm := K.symm, edge_vert := K.edge_vert, adj_sub := @h }

private lemma reParent_reg {G J : SimpleGraph V} (K : G.Subgraph)
    (h : ∀ ⦃a b⦄, K.Adj a b → J.Adj a b)
    (i : LocallyFinite K.coe) (j : LocallyFinite (reParent K h).coe)
    (hk : @IsRegularOfDegree _ K.coe i 2) : @IsRegularOfDegree _ (reParent K h).coe j 2 := by
  change LocallyFinite K.coe at j
  obtain rfl : i = j := Subsingleton.elim ..
  exact hk

set_option maxHeartbeats 1500000 in
/-- Enlarge a packing by exactly the desired uncovered single edges and
    take the resulting pieces as a decomposition of a spanning subgraph. -/
theorem graph_of_pack_and_required (G : SimpleGraph V) (S : Set (Sym2 V))
    (hS : S ⊆ G.edgeSet) (D : Finset G.Subgraph)
    (hg : ∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1)
    (hd : Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet)) :
    ∃ J : SimpleGraph V, J ≤ G ∧ S ⊆ J.edgeSet ∧
      ∃ E : Finset J.Subgraph,
        (∀ H ∈ E, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
        IsDecomposition J E ∧ E.card ≤ D.card + (S \ ⋃ H ∈ D, H.edgeSet).ncard := by
  classical
  let U := ⋃ H ∈ D, H.edgeSet
  have hU : U ⊆ G.edgeSet := by
    intro e h
    obtain ⟨H, _, he⟩ := Set.mem_iUnion₂.mp h
    exact H.edgeSet_subset he
  let J : SimpleGraph V := fromEdgeSet (S ∪ U)
  have hE : J.edgeSet = S ∪ U := by
    change (fromEdgeSet _).edgeSet = _
    rw [edgeSet_fromEdgeSet]
    apply sdiff_eq_left.mpr
    exact Set.disjoint_left.mpr fun e he => G.edgeSet_subset_compl_diagSet ((Set.union_subset hS hU) he)
  have hJ : J ≤ G := edgeSet_subset_edgeSet.mp (hE ▸ Set.union_subset hS hU)
  let shrink (H : {H // H ∈ D}) : J.Subgraph := reParent H.val (by
    intro v w h
    apply J.mem_edgeSet.mp
    rw [hE]
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨H.val, H.property, h⟩))
  let D' := D.attach.image shrink
  have hd' : Set.PairwiseDisjoint (D' : Set J.Subgraph) (fun H ↦ H.edgeSet) := by
    intro H hH K hK hne
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hK
    exact hd h.property k.property (fun heq ↦ hne (congrArg shrink (Subtype.ext heq)))
  have hUE : (⋃ H ∈ D', H.edgeSet) = U := by
    ext e
    constructor
    · intro h
      obtain ⟨H, hH, he⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hH
      exact Set.mem_iUnion₂.mpr ⟨K.val, K.property, he⟩
    · intro h
      obtain ⟨H, hH, he⟩ := Set.mem_iUnion₂.mp h
      let K : {H // H ∈ D} := ⟨H, hH⟩
      exact Set.mem_iUnion₂.mpr ⟨shrink K, Finset.mem_image_of_mem _ (D.mem_attach K), he⟩
  obtain ⟨E,hg',hD,hcount⟩ := Erdos184Prep.complete_packing D' hd'
  refine ⟨J,hJ,hE ▸ Set.subset_union_left,E,?_,hD,?_⟩
  · intro H hH
    rcases hg' H hH with h' | h'
    · obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp h'
      obtain h | h := hg K.val K.property
      · left
        refine ⟨h.1, ?_⟩
        exact @reParent_reg _ _ G J K.val _ _ _ h.2
      · right
        rw [← Erdos184Prep.ncard_edgeSet_eq_card_coe_edgeFinset] at h ⊢
        exact h
    · right
      convert! h'
  · rw [hE,hUE,Set.union_sdiff_right] at hcount
    exact hcount.trans (Nat.add_le_add_right (by simpa only [Finset.card_attach] using (Finset.card_image_le (f := shrink) (s := D.attach))) _)

end Erdos184Aux

import Submission.Packing

/-! Convert the edge-set packing to subgraphs on their own vertices. -/

namespace Erdos184

open SimpleGraph
universe u
variable {V : Type u} [Fintype V]

private def supportedSubgraph {G H : SimpleGraph V} (h : H ≤ G) : G.Subgraph where
  verts := H.support
  Adj := H.Adj
  adj_sub := fun ha ↦ h ha
  edge_vert := Adj.mem_support_left
  symm := H.symm

open scoped Classical in
private theorem goodPiece_subgraph {G H : SimpleGraph V} (h : H ≤ G) (p : GoodPiece H) :
    ∃ K : G.Subgraph, K.edgeSet = H.edgeSet ∧
      ((K.coe.Connected ∧ K.coe.IsRegularOfDegree 2) ∨ K.coe.edgeFinset.card = 1) := by
  rcases p with h1 | ⟨v, q, hq, heq⟩
  · let K := supportedSubgraph h
    have hK : K.edgeSet = H.edgeSet := rfl
    refine ⟨K, hK, Or.inr ?_⟩
    have hn : K.edgeSet.ncard = K.coe.edgeSet.ncard := by
      rw [← K.image_coe_edgeSet_coe]
      exact Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
    have hE : (K.coe.edgeFinset : Set (Sym2 K.verts)) = K.coe.edgeSet := coe_edgeFinset K.coe
    calc
      K.coe.edgeFinset.card = K.coe.edgeSet.ncard := by rw [← hE, Set.ncard_coe_finset]
      _ = H.edgeSet.ncard := hn.symm.trans (congrArg Set.ncard hK)
      _ = 1 := h1
  · let r := q.mapLe h
    have hr : r.IsCycle := (Walk.isCycle_mapLe _).2 hq
    refine ⟨r.toSubgraph, ?_, Or.inl ⟨r.toSubgraph_connected.coe, fun a ↦ ?_⟩⟩
    · rw [Walk.edgeSet_toSubgraph, Walk.edgeSet_mapLe_eq_edgeSet, heq]
    · rw [← card_neighborSet_eq_degree, Fintype.card_congr (Subgraph.coeNeighborSetEquiv a),
        ← Nat.card_eq_fintype_card]
      exact hr.ncard_neighborSet_toSubgraph_eq_two (r.mem_verts_toSubgraph.mp a.prop)

open scoped Classical in
/-- Recover a partition into subgraphs, with the cycle condition on the subgraph's vertex type. -/
theorem Packed.to_decomposition {G : SimpleGraph V} {b : ℝ} (h : Packed G b) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      G.IsDecomposition D ∧ (D.card : ℝ) ≤ b := by
  obtain ⟨P, hP, hDis, hGood, hB⟩ := h
  have hle (H : P) : H.val ≤ G := hP ▸ Finset.le_sup (f := id) H.property
  choose f hf hg using fun H : P ↦ goodPiece_subgraph (hle H) (hGood H H.property)
  let D := Finset.univ.image f
  have hhit (K : G.Subgraph) : K ∈ D ↔ ∃ H, f H = K := by simp [D]
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro K hK
    obtain ⟨H, rfl⟩ := (hhit K).mp hK
    exact hg H
  · intro H hH K hK hne
    obtain ⟨P₁, rfl⟩ := (hhit H).mp hH
    obtain ⟨P₂, rfl⟩ := (hhit K).mp hK
    change Disjoint (f P₁).edgeSet (f P₂).edgeSet
    rw [hf, hf]
    exact hDis P₁.property P₂.property (fun he ↦ hne (congrArg f (Subtype.ext he)))
  · ext e
    have hcover : e ∈ G.edgeSet ↔ ∃ H ∈ P, e ∈ H.edgeSet := by
      rw [← hP, mem_edgeSet_sup_finset]
    rw [hcover, Set.mem_iUnion₂]
    constructor
    · rintro ⟨K, hK, he⟩
      obtain ⟨H, rfl⟩ := (hhit K).mp hK
      exact ⟨H, H.property, hf H ▸ he⟩
    · rintro ⟨H, hH, he⟩
      let J : P := ⟨H, hH⟩
      refine ⟨f J, (hhit _).2 ⟨J, rfl⟩, ?_⟩
      rwa [hf J]
  · have hCard : D.card ≤ P.card := Finset.card_image_le.trans_eq (by simp)
    exact (by exact_mod_cast hCard : (D.card : ℝ) ≤ (P.card : ℝ)).trans hB

end Erdos184

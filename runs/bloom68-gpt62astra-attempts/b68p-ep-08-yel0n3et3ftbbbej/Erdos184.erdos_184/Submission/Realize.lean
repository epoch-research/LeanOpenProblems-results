import Submission.Packing

/-! Convert ambient unordered edge sets into subgraphs on their actual vertices. -/

namespace EG
open SimpleGraph Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

open scoped Classical in
private def Good {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1

open scoped Classical in
private theorem realize_piece (G : SimpleGraph V) (A : ES V) (ha : A ⊆ G.edgeFinset)
    (hp : Piece A) : ∃ H : G.Subgraph, Good H ∧ H.edgeSet = (A : Set (Sym2 V)) := by
  classical
  rcases hp with ⟨v,p,hcy,rfl⟩ | ⟨v,w,_,rfl⟩
  · have he (e) (h : e ∈ p.edges) : e ∈ G.edgeSet :=
      mem_edgeFinset.mp (ha (List.mem_toFinset.mpr h))
    let q := p.transfer G he
    have hc : q.IsCycle := hcy.transfer he
    refine ⟨q.toSubgraph, Or.inl ⟨q.toSubgraph_connected.coe, fun x => ?_⟩, ?_⟩
    · rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
      have eq := Nat.card_congr (Subgraph.coeNeighborSetEquiv x)
      simp only [Nat.card_coe_set_eq] at eq
      exact eq.trans (hc.ncard_neighborSet_toSubgraph_eq_two (q.mem_verts_toSubgraph.mp x.2))
    · ext e
      rw [q.mem_edges_toSubgraph]
      simp only [q, Walk.edges_transfer, mem_coe, List.mem_toFinset]
  · have hvw : G.Adj v w := mem_edgeFinset.mp (ha (mem_singleton_self _))
    let H := G.subgraphOfAdj hvw
    have he : H.edgeSet = {s(v,w)} := edgeSet_subgraphOfAdj hvw
    refine ⟨H, Or.inr ?_, by simpa only [coe_singleton] using he⟩
    have hn : H.coe.edgeFinset.card = H.edgeSet.ncard := by
      rw [← H.image_coe_edgeSet_coe, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
      exact (Set.ncard_eq_toFinset_card' _).symm
    rw [hn, he, Set.ncard_singleton]

open scoped Classical in
/-- Realize the cycle and edge certificates as an edge partition in the subgraph API. -/
theorem realize (G : SimpleGraph V) {k : ℕ} (h : Pack G.edgeFinset k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ k := by
  classical
  obtain ⟨C,hc,good,sep,cov⟩ := h
  have aux (A : C) : ∃ H : G.Subgraph, Good H ∧ H.edgeSet = (A.val : Set (Sym2 V)) :=
    realize_piece G A.val (cov ▸ subset_biUnion_of_mem id A.prop) (good A.val A.prop)
  choose H hgood hH using aux
  refine ⟨univ.image H, ?_, ⟨?_, ?_⟩, (card_image_le.trans (by simpa using hc))⟩
  · intro K hK
    obtain ⟨A,_,rfl⟩ := mem_image.mp hK
    exact hgood A
  · intro K hK L hL hne
    obtain ⟨A,_,rfl⟩ := mem_image.mp hK
    obtain ⟨B,_,rfl⟩ := mem_image.mp hL
    change Disjoint (H A).edgeSet (H B).edgeSet
    rw [hH, hH, disjoint_coe]
    exact sep A.prop B.prop (fun he => hne (congrArg H (Subtype.ext he)))
  · apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun K => Set.iUnion_subset fun _ => K.edgeSet_subset
    · intro e he
      have hg := G.mem_edgeFinset.mpr he
      rw [← cov] at hg
      obtain ⟨a,ha,hae⟩ := mem_biUnion.mp hg
      refine Set.mem_iUnion₂.mpr ⟨H ⟨a,ha⟩, mem_image_of_mem _ (mem_univ _), ?_⟩
      rw [hH]
      exact hae

end EG

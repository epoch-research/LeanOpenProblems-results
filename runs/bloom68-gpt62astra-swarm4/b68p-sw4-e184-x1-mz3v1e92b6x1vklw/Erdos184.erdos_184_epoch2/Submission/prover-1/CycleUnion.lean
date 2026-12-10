import Submission.Parts

/-! # Covering the union of edge-disjoint cycles and extra edges -/

open SimpleGraph

namespace Erdos184.Packing

variable {V J : Type*} [Fintype V]

private theorem P_finset_sup_le_card (C : J → SimpleGraph V)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (hc : ∀ j, P (C j) ≤ 1)
    (s : Finset J) : P (s.sup C) ≤ s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    have h : Disjoint (C j) (s.sup C) :=
      Finset.disjoint_sup_right.mpr fun _ hi ↦ hd (ne_of_mem_of_not_mem hi hj).symm
    rw [Finset.sup_cons, Finset.card_cons, Nat.add_comm _ 1]
    exact (P_sup_le h).trans (Nat.add_le_add (hc j) ih)

/-- Cover a family of pairwise edge-disjoint cycles and any set `F` of ambient edges.
Edges of `F` already on a cycle need no singleton part. -/
theorem exists_cover_cycles_and_edges (G : SimpleGraph V) [Fintype J] (x : J → V)
    (q : (j : J) → G.Walk (x j) (x j)) (hq : ∀ j, (q j).IsCycle)
    (hd : Pairwise fun i j ↦ Disjoint (q i).edgeSet (q j).edgeSet)
    (F : Set (Sym2 V)) (hFG : F ⊆ G.edgeSet) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet = F ∪ (⋃ j, (q j).edgeSet) ∧
      P H ≤ F.ncard + Fintype.card J := by
  classical
  let C (j : J) := (q j).toSubgraph.spanningCoe
  have hC (j : J) : (C j).edgeSet = (q j).edgeSet := (q j).edgeSet_toSubgraph
  let K := Finset.univ.sup C
  have hK : K.edgeSet = ⋃ j, (q j).edgeSet := by
    simp only [K, Finset.sup_univ_eq_iSup, edgeSet_iSup, hC]
  have hKG : K ≤ G := Finset.sup_le fun j _ ↦ (q j).toSubgraph.spanningCoe_le
  have hPK : P K ≤ Fintype.card J := P_finset_sup_le_card C
    (fun i j hij ↦ disjoint_edgeSet.mp (by simpa only [hC] using hd hij))
    (fun j ↦ P_spanningCoe_le_one _ (isCycleOrEdge_toSubgraph (hq j))) Finset.univ
  let R := fromEdgeSet (F \ K.edgeSet)
  have hR : R.edgeSet = F \ K.edgeSet :=
    (edgeSet_fromEdgeSet _).trans (Set.disjoint_left.mpr
      (Set.sdiff_subset.trans (hFG.trans G.edgeSet_subset_compl_diagSet))).sdiff_eq_left
  have hRF : R.edgeSet ⊆ F := hR.le.trans Set.sdiff_subset
  have hRK : Disjoint R K := (fromEdgeSet_disjoint K _).mpr Set.disjoint_sdiff_left
  have hPR : P R ≤ F.ncard := calc
    P R ≤ R.edgeFinset.card := P_le_edgeFinset_card R
    _ = R.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
    _ ≤ F.ncard := Set.ncard_le_ncard hRF
  refine ⟨R ⊔ K, sup_le (edgeSet_subset_edgeSet.mp (hRF.trans hFG)) hKG, ?_, ?_⟩
  · rw [edgeSet_sup, hR, Set.sdiff_union_self, hK]
  · exact (P_sup_le hRK).trans (Nat.add_le_add hPR hPK)

end Erdos184.Packing

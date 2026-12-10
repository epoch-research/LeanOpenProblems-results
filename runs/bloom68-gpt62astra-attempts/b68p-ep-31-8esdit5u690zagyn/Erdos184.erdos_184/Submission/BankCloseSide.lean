import Submission.BankClosePieces

/-! # Closing the paths assigned to one bank

The input graph misses the designated bank. The closed cycles cover this graph,
and the only additional edges they use belong to the designated pool.
-/

open SimpleGraph Finset

namespace EG184.BankClose

variable {V Z : Type*} [Fintype V] {G H : SimpleGraph V} {n : ℕ} {B : Bool → Finset V}

private theorem slotEdges_disjoint {i : Bool} {D : BoundedPathPartition H}
    (A : D.SpokeSlots B i) (S : Spokes G n B) :
    Pairwise fun k l => Disjoint (spokeEdge S (A.u k) ⊔ spokeEdge S (A.v k))
      (spokeEdge S (A.u l) ⊔ spokeEdge S (A.v l)) := by
  have hd {a b : Fin D.size ⊕ Fin D.size} (hn : a ≠ b) :
      Disjoint (spokeEdge S (Sum.elim A.u A.v a)) (spokeEdge S (Sum.elim A.u A.v b)) :=
    spokeEdges_disjoint S (fun he => hn (A.inj he))
  exact pairwise_sup
    (fun k l hn => hd (a := .inl k) (b := .inl l) (fun e => hn (Sum.inl.inj e)))
    (fun k l hn => hd (a := .inr k) (b := .inr l) (fun e => hn (Sum.inr.inj e)))
    (fun k l => hd (a := .inl k) (b := .inr l) Sum.inl_ne_inr)

/-- Close a whole path partition, at most one cycle per vertex. Disjointness
between cycles is only edge-disjointness; their bank paths may share vertices. -/
theorem close_side {z : V → Z} (hz : ∀ ⦃x y⦄, G.Adj x y → z x = z y)
    (hV : Fintype.card V ≤ n) (S : Spokes G n B)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (i : Bool)
    (route : RoutesBank G z n (B i)) (hHG : H ≤ G) (hpool : Disjoint H (pool S i))
    (hout : ∀ ⦃x y⦄, H.Adj x y → x ∉ B i ∧ y ∉ B i) :
    ∃ C, H ≤ C ∧ C ≤ H ⊔ pool S i ∧ Fits C n := by
  classical
  obtain ⟨D⟩ := exists_bounded_path_partition H
  let A := D.spokeSlotsOfAvoids B i hout
  have hu (k) : G.Adj (D.piece k).src (S.port (A.u k)) := A.src_u k ▸ S.adj (A.u k)
  have hv (k) : G.Adj (D.piece k).dst (S.port (A.v k)) := A.src_v k ▸ S.adj (A.v k)
  have same (k) : z (S.port (A.u k)) = z (S.port (A.v k)) :=
    ((hz (hu k)).symm.trans (label_eq hz ((D.piece k).walk.mapLe hHG))).trans (hz (hv k))
  obtain ⟨q, hq, hdq⟩ := route D.size (D.size_le.trans hV) _ _
    (fun k => ⟨(A.port_mem S k).1, (A.port_mem S k).2, same k⟩) (A.routesBank_load S)
  let P (k : Fin D.size) := Routing.footprint (D.piece k).walk
  let E (k : Fin D.size) := spokeEdge S (A.u k) ⊔ spokeEdge S (A.v k)
  let Q (k : Fin D.size) := Routing.footprint (q k)
  let C (k : Fin D.size) := P k ⊔ (E k ⊔ Q k)
  have hP (k) : P k ≤ H := (D.piece k).walk.toSubgraph.spanningCoe_le
  have hE (k) : E k ≤ sideSpokes S i := sup_le (spokeEdge_le S (A.side_u k)) (spokeEdge_le S (A.side_v k))
  have hQ (k) : Q k ≤ inside G (B i) := fun x y h =>
    ⟨(q k).toSubgraph.adj_sub h, (hq k).2 x ((q k).mem_support_of_adj_toSubgraph h),
      (hq k).2 y ((q k).mem_support_of_adj_toSubgraph h.symm)⟩
  have hconn (k) : E k ⊔ Q k ≤ pool S i := sup_le_sup (hE k) (hQ k)
  have hPP : Pairwise fun k l => Disjoint (P k) (P l) := by
    intro k l hkl
    apply disjoint_edgeSet.mp
    simp only [P, Routing.footprint_edgeSet]
    exact Set.disjoint_left.mpr fun _ hk hl => Finset.disjoint_left.mp (D.disjoint hkl) hk hl
  have hQQ : Pairwise fun k l => Disjoint (Q k) (Q l) := by
    intro k l hkl
    apply disjoint_edgeSet.mp
    simpa only [Q, Routing.footprint_edgeSet] using hdq hkl
  have hEQ (k l) : Disjoint (E k) (Q l) := (inside_disjoint_spokes S hB i).symm.mono
    ((hE k).trans (sideSpokes_le S i)) (hQ l)
  have hCC : Pairwise fun k l => Disjoint (C k) (C l) :=
    pairwise_sup hPP (pairwise_sup (slotEdges_disjoint A S) hQQ hEQ)
      (fun k l => hpool.mono (hP k) (hconn l))
  have fitsC (k) : Fits (C k) 1 := by
    have hsep : (D.piece k).walk.support.Disjoint (q k).support := fun w hp hb =>
      support_outside hout _ (D.distinct_ends k) w hp ((hq k).2 w hb)
    simpa only [C, P, E, Q, spokeEdge, A.src_u, A.src_v] using
      fits_closed_piece hHG (D.piece k).walk (D.piece k).isPath (D.distinct_ends k)
        (hu k) (hv k) (q k) (hq k).1 hsep
  refine ⟨⨆ k, C k, ?_, iSup_le fun k => sup_le_sup (hP k) (hconn k), ?_⟩
  · intro x y hxy
    obtain ⟨k, hk, _⟩ := D.existsUnique_mem (mem_edgeFinset.mpr (show s(x,y) ∈ H.edgeSet from hxy))
    exact iSup_adj.mpr ⟨k, Or.inl (Walk.adj_toSubgraph_iff_mem_edges.mpr hk)⟩
  · apply fits_mono (fits_iSup C (fun _ => 1) hCC fitsC)
    simpa using (show (D.size : ℝ) ≤ n from Nat.cast_le.mpr (D.size_le.trans hV))

end EG184.BankClose

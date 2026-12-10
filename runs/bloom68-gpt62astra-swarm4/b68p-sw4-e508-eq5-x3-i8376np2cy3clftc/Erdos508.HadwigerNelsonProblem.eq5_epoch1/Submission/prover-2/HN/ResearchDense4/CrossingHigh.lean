import Submission.HN.ResearchDense4.CrossingChart
import Submission.HN.ResearchDense4.CrossingDomain
import Submission.HN.ResearchDense4.CrossingZero


namespace HN4.Chart
open Set Metric Crossing


def highSet (C : Chart) : Set Plane := {x | 3 ≤ (C.L x).card}

private abbrev TripleIndex := {t : Label × Label × Label //
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
private abbrev triplePiece (C : Chart) (t : TripleIndex) :=
  C.F t.val.1 ∩ (C.F t.val.2.1 ∩ C.F t.val.2.2)

private theorem high_eq (C : Chart) : C.highSet = ⋃ t : TripleIndex, triplePiece C t := by
  ext x
  change 2 < (C.L x).card ↔ _
  rw [Finset.two_lt_card_iff, mem_iUnion]
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩
    exact ⟨⟨(a,b,c),hab,hac,hbc⟩, C.mem_L.mp ha, C.mem_L.mp hb, C.mem_L.mp hc⟩
  · rintro ⟨⟨⟨a,b,c⟩,hab,hac,hbc⟩,ha,hb,hc⟩
    exact ⟨a,b,c, C.mem_L.mpr ha, C.mem_L.mpr hb, C.mem_L.mpr hc, hab, hac, hbc⟩

theorem isClosed_highSet (C : Chart) : IsClosed C.highSet := by
  rw [high_eq]; exact isClosed_iUnion_of_finite fun _ => isClosed_closure.inter
    (isClosed_closure.inter isClosed_closure)


theorem totallyDisconnected_inter_highSet (C : Chart) {K : Set Plane} (hk : IsCompact K) :
    IsTotallyDisconnected (K ∩ C.highSet) := by
  rw [high_eq]
  exact totallyDisconnected_compact_inter_iUnion _ (fun _ => isClosed_closure.inter
    (isClosed_closure.inter isClosed_closure)) (fun t S hS hcon =>
      C.triple_preconnected_subsingleton hcon t.property.1 t.property.2.1 t.property.2.2
        (hS.trans inter_subset_left) (fun _ hz => (hS hz).2.1) (fun _ hz => (hS hz).2.2)) hk


theorem totallyDisconnected_highSet (C : Chart) : IsTotallyDisconnected C.highSet :=
  totallyDisconnected_of_compact_inter C.isClosed_highSet fun _ hk =>
    C.totallyDisconnected_inter_highSet hk


theorem compact_partition_highSet (C : Chart) {x : Plane} (hx : x ∈ C.highSet)
    {O : Set Plane} (ho : IsOpen O) (hxo : x ∈ O) :
    ∃ A B : Set Plane, IsCompact A ∧ IsClosed B ∧ x ∈ A ∧ A ⊆ O ∧ Disjoint A B ∧ A ∪ B = C.highSet :=
  compact_clopen_partition_neighborhood C.isClosed_highSet
    (fun _ hk => C.totallyDisconnected_inter_highSet hk) ho hxo hx


theorem isPathConnected_sdiff_highSet (C : Chart) {V : Set Plane} (hv : IsOpen V)
    (hcon : IsConnected V) : IsPathConnected (V \ C.highSet) := by
  apply isPathConnected_sdiff_of_locally_totallyDisconnected hv hcon (hv.sdiff C.isClosed_highSet)
  intro x _
  exact ⟨1, zero_lt_one, fun K hK hcon =>
    C.totallyDisconnected_inter_highSet (isCompact_closedBall x 1) K
      (hK.trans (inter_subset_inter_left _ ball_subset_closedBall)) hcon⟩

end HN4.Chart

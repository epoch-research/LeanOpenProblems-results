import Submission.RouterAPI
import Submission.RouteBatchesChain

/-! # Closing batches into edge-disjoint simple cycles

The vertex exclusion set is reset for each batch; the spent edges are not.
The permutation in `Packing` gives disjointness of different batch payloads,
while the connector paths stay outside the entire `W`-internal graph.
-/

namespace EG.Route

variable {V : Type*} [DecidableEq V]

namespace Closing

private theorem routeJobs {W R : Finset V} {E H : ES V} {rel : V → V → Prop} {m f d t : ℕ}
    (hWR : Disjoint W R) (join : CanJoin E W R rel m f d t) (bs : Jobs V)
    (ready : ∀ b ∈ bs, Ready W rel b t f) (hn : (payload bs).Nodup)
    (hF : (payload bs).toFinset ⊆ inside E W)
    (cap : Budget W E H m d (bs.flatten.length * t) (terminals bs)) :
    ∃ Q, Spent W E H Q (bs.flatten.length * t) (terminals bs) ∧
      Part ((payload bs).toFinset ∪ Q) bs.length := by
  induction bs generalizing H with
  | nil => exact ⟨∅, by simpa [terminals] using Spent.empty W E H, by simpa [payload] using (Part.empty (V := V))⟩
  | cons b bs ih =>
    have hcost : (b :: bs).flatten.length * t = b.length * t + bs.flatten.length * t := by
      simp only [List.flatten_cons, List.length_append, Nat.add_mul]
    have hxs : terminals (b :: bs) = b.flatMap Rod.ends ++ terminals bs := rfl
    have hparts : (payload (b :: bs)).toFinset = (b.flatMap Rod.edgeList).toFinset ∪ (payload bs).toFinset :=
      List.toFinset_append ..
    rw [hcost, hxs] at cap ⊢
    rw [hparts] at hF ⊢
    obtain ⟨S, hs, cycle⟩ := routeBatch hWR join (ready b (.head _)) cap.first
    obtain ⟨T, ht, cs⟩ := ih (fun c hc => ready c (.tail _ hc)) (List.nodup_append'.mp hn).2.1
      (Finset.union_subset_right hF) (cap.advance hs)
    have payloadDisj : Disjoint (b.flatMap Rod.edgeList).toFinset (payload bs).toFinset :=
      Finset.disjoint_left.mpr fun _ ha hb => (List.nodup_append'.mp hn).2.2
        (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
    have spentDisj : Disjoint S T := Finset.disjoint_left.mpr fun _ he hT =>
      (Finset.mem_sdiff.mp (ht.sub hT)).2 (Finset.mem_union_right _ he)
    have hd : Disjoint ((b.flatMap Rod.edgeList).toFinset ∪ S) ((payload bs).toFinset ∪ T) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨payloadDisj, ht.outside.symm.mono_left (Finset.union_subset_left hF)⟩,
         Finset.disjoint_union_right.mpr ⟨hs.outside.mono_right (Finset.union_subset_right hF), spentDisj⟩⟩
    refine ⟨S ∪ T, hs.append ht, ?_⟩
    simpa only [List.length_cons, Nat.add_comm 1, Finset.union_assoc, Finset.union_comm,
      Finset.union_left_comm] using Part.union hd cycle cs

end Closing

/-- Close each batch of the packing using the oracle, charging only connector
edges to the cardinality budget and only terminal incidences on `W`. -/
theorem closing {V : Type*} [DecidableEq V] : ClosingLemma V := by
  intro W R E F used rel bs m f d t hWR hused hF pack hsize hwidth hload join
  have eqF : (payload bs).toFinset = F := by
    simpa using List.toFinset_eq_of_perm _ _ pack.partition
  obtain ⟨Q, spend, part⟩ := Closing.routeJobs hWR join bs
    (fun b hb => ⟨pack.nonempty b hb, pack.nodup b hb, pack.support b hb, pack.aligned b hb, hwidth b hb⟩)
    (pack.partition.nodup_iff.mpr F.nodup_toList) (eqF ▸ hF) ⟨hused, hsize, hload⟩
  exact ⟨Q, ⟨spend.sub, spend.outside, eqF ▸ part⟩, spend.size, spend.load⟩

end EG.Route

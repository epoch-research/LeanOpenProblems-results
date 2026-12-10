import Submission.BatchRequests
import Submission.Stitch

/-!
# Packing all routed batches

Each request owns two edge sets: those of its demand and of its connector.
We stitch the requests in each nonempty slot into one cycle, then concatenate
these singleton packs (and empty packs for empty slots) in batch order.
-/

namespace EG184

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If a connector's interior avoids `B`, every edge of the connector has
an endpoint outside `B`. Length at least two rules out a direct port-to-port edge. -/
theorem Demand.edge_has_vertex_outside (p : Demand G) {B : Finset V}
    (hlen : 2 ≤ p.walk.length) (hB : Disjoint p.interior B)
    {e : Sym2 V} (he : e ∈ p.walk.edges) : ∃ v ∈ e, v ∉ B := by
  obtain ⟨v, hv, hve⟩ := p.edge_meets_interior hlen (p.mem_edges.mpr he)
  exact ⟨v, hve, Finset.disjoint_left.mp hB hv⟩

variable {D : List (List (Demand G))}

/-- Union over the request occurrences in one batch. -/
private def slotUnion [DecidableEq (Sym2 V)] (E : ReqIx D → Finset (Sym2 V))
    (i : Fin D.length) : Finset (Sym2 V) :=
  Finset.univ.biUnion (fun j : Fin (D.get i).length => E ⟨i, j⟩)

/-- Stitch a nonempty slot, or emit no piece if there is nothing to stitch. -/
private theorem stitchSlot [DecidableEq (Sym2 V)] (c : ReqIx D → Demand G) (i : Fin D.length)
    (H : StitchData (D.get i).get (fun j => c ⟨i, j⟩))
    (hlen : ∀ q, 2 ≤ (c q).walk.length) :
    ∃ L : List (Piece G), IsPack L ∧
      covered L = slotUnion (fun q => (ReqIx.demand q).edges ∪ (c q).edges) i ∧ L.length ≤ 1 := by
  by_cases hk : 0 < (D.get i).length
  · obtain ⟨w, hw, he⟩ := stitch_cycle hk H (fun j => hlen ⟨i, j⟩)
    refine ⟨[.cycle w hw], by simp, ?_, by simp⟩
    simp only [covered_cons, covered_nil, Finset.union_empty, he, slotUnion, ReqIx.demand_mk,
      Finset.biUnion_union]
  · refine ⟨[], isPack_nil, ?_, by simp⟩
    apply Finset.ext
    intro e
    simp only [covered_nil, Finset.notMem_empty, false_iff, slotUnion, Finset.mem_biUnion]
    rintro ⟨j, _, _⟩
    exact hk (Nat.zero_lt_of_lt j.isLt)

/-- Gather the per-slot packs in batch order. We keep occurrence indices until the
end: pieces from different slots are disjoint because their requests are distinct. -/
private theorem gatherSlots [DecidableEq (Sym2 V)] {E : ReqIx D → Finset (Sym2 V)}
    (hd : Pairwise (fun q t => Disjoint (E q) (E t)))
    (hslot : ∀ i, ∃ L : List (Piece G), IsPack L ∧ covered L = slotUnion E i ∧ L.length ≤ 1) :
    ∃ L : List (Piece G), IsPack L ∧ covered L = Finset.univ.biUnion E ∧ L.length ≤ D.length := by
  choose block hp he hn using hslot
  have cross {i j : Fin D.length} (hij : i ≠ j) : Disjoint (covered (block i)) (covered (block j)) := by
    rw [he i, he j]
    refine (Finset.disjoint_biUnion_left ..).mpr fun a _ =>
      (Finset.disjoint_biUnion_right ..).mpr fun b _ => ?_
    exact hd (fun h => hij (congrArg ReqIx.slot h))
  have sub {p : Piece G} {i : Fin D.length} (h : p ∈ block i) : p.edges ⊆ covered (block i) :=
    fun _ hpe => mem_covered.mpr ⟨p, h, hpe⟩
  refine ⟨(List.ofFn block).flatten, ?_, ?_, ?_⟩
  · refine List.pairwise_flatten.mpr ⟨List.forall_mem_ofFn_iff.mpr hp, List.pairwise_ofFn.mpr ?_⟩
    intro i j hij p hpi t htj
    exact (cross hij.ne).mono (sub hpi) (sub htj)
  · ext e
    calc
      e ∈ covered (List.ofFn block).flatten ↔ ∃ i, e ∈ covered (block i) := by
        simp only [mem_covered, List.mem_flatten, List.mem_ofFn]
        constructor
        · rintro ⟨p, ⟨_, ⟨i, rfl⟩, hpi⟩, hep⟩
          exact ⟨i, p, hpi, hep⟩
        · rintro ⟨i, p, hpi, hep⟩
          exact ⟨p, ⟨_, ⟨i, rfl⟩, hpi⟩, hep⟩
      _ ↔ e ∈ Finset.univ.biUnion E := by
        simp only [he, slotUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Sigma.exists]
  · rw [List.length_flatten, List.map_ofFn, Fin.sum_ofFn]
    exact (Finset.sum_le_sum (g := fun _ => 1) (fun i _ => hn i)).trans_eq (by simp)

/-- Stitch all the paths returned by the port allocator. Empty batches cost no piece;
the only edges added to the demand cover have an endpoint outside `B`. -/
theorem routed_batches_to_pack [Fintype V] [DecidableEq V] (G : SimpleGraph V) (B : Finset V)
    (D : List (List (Demand G))) {r : ℕ}
    (hB : ∀ p ∈ D.flatten, p.verts ⊆ B) (hP : DemandPack D.flatten)
    (hdis : ∀ b ∈ D, DisjointBatch b)
    (paths : ∀ q : ReqIx D, G.Walk (ReqIx.src q) (ReqIx.dst q))
    (hpath : ∀ q, (paths q).IsPath ∧ 2 ≤ (paths q).length ∧ (paths q).length ≤ r ^ 7 ∧
      ∀ x ∈ (paths q).support, x = ReqIx.src q ∨ x = ReqIx.dst q ∨ x ∉ B)
    (hedges : Pairwise (fun i j => Disjoint (paths i).edges.toFinset (paths j).edges.toFinset))
    (hslotSep : ∀ i j, i ≠ j → ReqIx.slot i = ReqIx.slot j → ∀ x, x ∉ B →
      x ∈ (paths i).support → x ∉ (paths j).support) :
    ∃ L : List (Piece G), IsPack L ∧
      covered L = demandCover D.flatten ∪ Finset.univ.biUnion (fun q : ReqIx D => (paths q).edges.toFinset) ∧
      L.length ≤ D.length ∧ (∀ q : ReqIx D, ∀ e ∈ (paths q).edges, ∃ v ∈ e, v ∉ B) := by
  let c (q : ReqIx D) : Demand G :=
    ⟨ReqIx.src q, ReqIx.dst q, paths q, (hpath q).1, ReqIx.src_ne_dst hdis q⟩
  have hlen (q : ReqIx D) : 2 ≤ (c q).walk.length := (hpath q).2.1
  have cedges (q : ReqIx D) : (c q).edges = (paths q).edges.toFinset :=
    Finset.ext fun _ => (c q).mem_edges.trans List.mem_toFinset.symm
  have outside (q : ReqIx D) : Disjoint (c q).interior B :=
    ((c q).interior_disjoint_iff B).mpr (hpath q).2.2.2
  have fresh (q t : ReqIx D) : Disjoint (c q).interior (ReqIx.demand t).verts :=
    (outside q).mono_right (hB _ (ReqIx.demand_mem t))
  have separate {q t : ReqIx D} (hne : q ≠ t) (hs : ReqIx.slot q = ReqIx.slot t) :
      Disjoint (c q).interior (c t).interior := by
    refine Finset.disjoint_left.mpr fun {x} hx hy => ?_
    have support (i : ReqIx D) (hi : x ∈ (c i).interior) : x ∈ (paths i).support :=
      (c i).mem_verts.mp ((c i).mem_interior.mp hi).1
    exact hslotSep q t hne hs x (Finset.disjoint_left.mp (outside q) hx) (support q hx) (support t hy)
  -- Demand/connector disjointness holds globally, not just for requests in the same slot.
  have mixed (q t : ReqIx D) : Disjoint (c q).edges (ReqIx.demand t).edges :=
    (c q).edges_disjoint_of_interior_disjoint _ (hlen q) (fresh q t)
  let E (q : ReqIx D) := (ReqIx.demand q).edges ∪ (c q).edges
  have hd : Pairwise (fun q t => Disjoint (E q) (E t)) := by
    intro q t hne
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨ReqIx.pairwise_edges hP hne, (mixed t q).symm⟩,
      Finset.disjoint_union_right.mpr ⟨mixed q t, ?_⟩⟩
    simpa only [cedges] using hedges hne
  obtain ⟨L, hL, hcov, hn⟩ := gatherSlots hd fun i => stitchSlot c i
    ⟨fun _ => rfl, fun _ => rfl, ReqIx.verts_pairwise_in_slot hdis i,
      fun j k => fresh ⟨i, j⟩ ⟨i, k⟩,
      fun {_ _} hjk => separate ((ReqIx.inSlot i).injective.ne hjk) rfl⟩ hlen
  refine ⟨L, hL, ?_, hn, fun q _ h => (c q).edge_has_vertex_outside (hlen q) (outside q) h⟩
  rw [hcov, ReqIx.demandCover_eq_biUnion D]
  simp only [E, Finset.biUnion_union, cedges]

end EG184

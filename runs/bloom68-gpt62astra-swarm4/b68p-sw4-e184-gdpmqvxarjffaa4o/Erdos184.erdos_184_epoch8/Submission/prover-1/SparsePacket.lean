import Submission.Kernel
import Submission.DFSPartition

/-!
# Bounded-circumference packets on a finite vertex set

`EG.exists_sparsePackets` partitions a loopless edge finset into packets of order at most
`k + t`. Its input and output live in the original vertex type, which need not be finite.
The total vertex budget is cross-multiplied over `ℕ`; the edge budget is an exact multiset
identity. `EG.SparsePacketPartition.glue` assembles recursive `EG.Part` proofs on the packets.
-/

namespace EG
open SimpleGraph

variable {V : Type*}

/-- A finite vertex set and a finite set of unoriented edges, both in the ambient type. -/
abbrev Packet (V : Type*) := Finset V × Finset (Sym2 V)

/-- The data needed to recurse on packets. The edge sum counts multiplicities, unlike a union. -/
structure SparsePacketPartition (S : Finset V) (E : Finset (Sym2 V)) (k t : ℕ)
    (P : List (Packet V)) : Prop where
  on : ∀ q ∈ P, On q.1 q.2
  vertex_subset : ∀ q ∈ P, q.1 ⊆ S
  edge_subset : ∀ q ∈ P, q.2 ⊆ E
  order : ∀ q ∈ P, q.1.card ≤ k + t
  total_order : k * (P.map (fun q ↦ q.1.card)).sum ≤ (k + 2 * t) * S.card
  edge_sum : E.val = (P.map (fun q ↦ q.2.val)).sum

/-- DFS walk formulation. `partition_on` is applied to `S` itself: no ambient `Fintype`,
vertex relabeling or induced-graph coercions occur in the interface. -/
theorem exists_sparsePackets_of_circumferenceLE {S : Finset V} {E : Finset (Sym2 V)} {k t : ℕ}
    (h : On S E) (hk : 0 < k) (ht : 0 < t)
    (hc : DFSPartition.CircumferenceLE (fromEdgeSet (E : Set (Sym2 V))) t) :
    ∃ P : List (Packet V), SparsePacketPartition S E k t P := by
  classical
  let G := fromEdgeSet (E : Set (Sym2 V))
  obtain ⟨D, hD, hord, htot⟩ := DFSPartition.partition_on G S hk hc
  let pack (H : G.Subgraph) : Packet V :=
    (S.filter fun v ↦ v ∈ H.verts, E.filter fun e ↦ e ∈ H.edgeSet)
  have hcard (H : G.Subgraph) (hH : H ∈ D) : (pack H).1.card = H.verts.ncard := by
    have hs : H.verts ⊆ (S : Set V) := by
      rw [← hD.verts]; exact Set.subset_biUnion_of_mem hH
    have hv : ((pack H).1 : Set V) = H.verts := by
      ext v
      exact ⟨fun hv ↦ (Finset.mem_filter.mp hv).2, fun hv ↦ Finset.mem_filter.mpr ⟨hs hv, hv⟩⟩
    rw [← Set.ncard_coe_finset, hv]
  have hdisj : (D : Set G.Subgraph).PairwiseDisjoint (fun H ↦ (pack H).2) := by
    intro A hA B hB hne
    apply Finset.disjoint_left.mpr
    intro e ha hb
    exact Set.disjoint_left.mp (hD.disj hA hB hne) (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2
  have heq : E = D.disjiUnion (fun H ↦ (pack H).2) hdisj := by
    ext e
    rw [Finset.mem_disjiUnion]
    constructor
    · intro he
      have hcov : e ∈ ⋃ H ∈ D, H.edgeSet := by
        rw [hD.edges]
        induction e using Sym2.ind with
        | h x y =>
          obtain ⟨hn, hs⟩ := h _ he
          exact ⟨hs _ (Sym2.mem_mk_left ..), hs _ (Sym2.mem_mk_right ..), he,
            fun hxy ↦ hn (Sym2.mk_isDiag_iff.mpr hxy)⟩
      obtain ⟨H, hH, heH⟩ : ∃ H ∈ D, e ∈ H.edgeSet := by
        simpa only [Set.mem_iUnion, exists_prop] using hcov
      exact ⟨H, hH, Finset.mem_filter.mpr ⟨he, heH⟩⟩
    · rintro ⟨H, _, he⟩; exact (Finset.mem_filter.mp he).1
  have hmem {q : Packet V} (hq : q ∈ D.toList.map pack) : ∃ H ∈ D, pack H = q := by
    simpa only [List.mem_map, Finset.mem_toList] using hq
  refine ⟨D.toList.map pack, ?_⟩
  constructor
  · intro q hq
    obtain ⟨H, _, rfl⟩ := hmem hq
    intro e he
    obtain ⟨heE, heH⟩ := Finset.mem_filter.mp he
    exact ⟨(h _ heE).1, fun v hv ↦ Finset.mem_filter.mpr
      ⟨(h _ heE).2 v hv, Subgraph.mem_verts_of_mem_edge heH hv⟩⟩
  · intro q hq
    obtain ⟨H, _, rfl⟩ := hmem hq
    exact Finset.filter_subset ..
  · intro q hq
    obtain ⟨H, _, rfl⟩ := hmem hq
    exact Finset.filter_subset ..
  · intro q hq
    obtain ⟨H, hH, rfl⟩ := hmem hq
    rw [hcard H hH]
    exact (hord H hH).trans (by omega)
  · simp only [List.map_map, Finset.sum_map_toList, Function.comp_def]
    rw [Finset.sum_congr rfl hcard]
    exact htot.trans (Nat.mul_le_mul_right S.card (by omega))
  · rw [List.map_map, Finset.sum_map_toList]
    exact congrArg Finset.val heq

/-- A graph cycle has a closed elementary vertex sequence in the kernel convention. -/
theorem cycleSeq_support_of_isCycle {G : SimpleGraph V} {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) : CycleSeq p.support := by
  let l := p.tail.support.dropLast
  have hr : p.support = (v :: l) ++ [v] := by
    change p.support = v :: (p.tail.support.dropLast ++ [v])
    rw [p.tail.dropLast_support_concat, p.cons_support_tail hp.not_nil]
  refine ⟨v, l, hr, ?_, ?_⟩
  · have hn := hp.nodup_dropLast_support
    rwa [hr, List.dropLast_concat] at hn
  · have hlen := p.length_support
    rw [hr, List.length_append, List.length_cons, List.length_singleton] at hlen
    have := hp.three_le_length
    omega

/-- Form suited to deleting cycles: the whole list of edges must be a submultiset of `E.val`. -/
theorem exists_sparsePackets_of_submultiset {S : Finset V} {E : Finset (Sym2 V)} {k t : ℕ}
    (h : On S E) (hk : 0 < k) (ht : 0 < t)
    (hc : ∀ p : List V, CycleSeq p → (↑(links p) : Multiset _) ≤ E.val → (links p).length ≤ t) :
    ∃ P : List (Packet V), SparsePacketPartition S E k t P := by
  apply exists_sparsePackets_of_circumferenceLE h hk ht
  intro v p hp
  have hed : links p.support = p.edges := Walk.edges_eq_zipWith_support.symm
  have he : (↑p.edges : Multiset _) ≤ E.val := by
    apply (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hp.edges_nodup)).2
    intro e he
    have he' := p.edges_subset_edgeSet he
    rw [edgeSet_fromEdgeSet] at he'
    exact he'.1
  have hlen := hc p.support (cycleSeq_support_of_isCycle hp) (hed ▸ he)
  simpa only [hed, Walk.length_edges] using hlen

/-- List formulation: no elementary cycle using edges of `E` has more than `t` edges. -/
theorem exists_sparsePackets {S : Finset V} {E : Finset (Sym2 V)} {k t : ℕ}
    (h : On S E) (hk : 0 < k) (ht : 0 < t)
    (hc : ∀ p : List V, CycleSeq p → (∀ e ∈ links p, e ∈ E) → (links p).length ≤ t) :
    ∃ P : List (Packet V), SparsePacketPartition S E k t P :=
  exists_sparsePackets_of_submultiset h hk ht fun p hp hle ↦
    hc p hp fun _ he ↦ Multiset.mem_of_le hle he

private theorem glue_packet_list (b : Packet V → ℕ) (P : List (Packet V))
    (h : ∀ q ∈ P, Part q.2.val (b q)) : Part (P.map (fun q ↦ q.2.val)).sum (P.map b).sum := by
  induction P with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons q P ih =>
    obtain ⟨A, hA, heA, hnA⟩ := h q List.mem_cons_self
    obtain ⟨B, hB, heB, hnB⟩ := ih (fun r hr ↦ h r (List.mem_cons_of_mem _ hr))
    refine ⟨A ++ B, fun p hp ↦ (List.mem_append.mp hp).elim (hA p) (hB p), ?_, ?_⟩
    · simp only [List.flatMap_append, ← Multiset.coe_add, heA, heB, List.map_cons, List.sum_cons]
    · simpa only [List.length_append, List.map_cons, List.sum_cons] using Nat.add_le_add hnA hnB

/-- Glue legal decompositions for each packet, adding their budgets exactly. -/
theorem SparsePacketPartition.glue {S : Finset V} {E : Finset (Sym2 V)} {k t : ℕ}
    {P : List (Packet V)} (hP : SparsePacketPartition S E k t P) (b : Packet V → ℕ)
    (h : ∀ q ∈ P, Part q.2.val (b q)) : Part E.val (P.map b).sum :=
  hP.edge_sum ▸ glue_packet_list b P h

end EG

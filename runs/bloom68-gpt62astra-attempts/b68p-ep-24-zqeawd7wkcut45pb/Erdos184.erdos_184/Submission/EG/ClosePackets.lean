import Submission.EG.ClosePacketCycles

/-! # Closing packets against a shared expanding supply

`closePackets` uses one indexed routing call for all packets. The witness
`U` is exactly that routing's used edge set. The cover multiset has one
simple cycle for each label in `I.image pkt`.
-/
namespace EG

/-- Package a pairwise edge-disjoint family of atoms as an exact multiset
cover. The multiset retains one occurrence per index. -/
theorem Cover.of_disjoint_atoms {ι : Type*} (K : Finset ι) (P : ι → Edges)
    (ha : ∀ k ∈ K, Atom (P k)) (hd : (K : Set ι).PairwiseDisjoint P) :
    Cover (K.biUnion P) (K.card : ℝ) := by
  refine ⟨K.val.map P, ?_, ?_, by simp⟩
  · intro Q hQ
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hQ
    exact ha k hk
  · rw [← Finset.disjiUnion_eq_biUnion K P hd, Finset.disjiUnion_val, Multiset.bind_map]

namespace Packets
open Route

variable {I : Finset Triple} {pkt : Triple → ℕ} {B : VSet} {E : Edges} {m D len : ℕ} {h : ℝ}

private theorem body_supply_disjoint (data : PacketData I pkt B m D) (onB : On B E) (i : I) :
    Disjoint i.val.edges E := by
  apply Finset.disjoint_left.mpr
  intro e he hE
  have hx := (data.vertex_ok _ i.prop).2.2.1
  simp only [Triple.edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact hx (onB hE).2.1
  · exact hx (onB hE).1

/-- Bodies of different triples are edge-disjoint globally, as are links;
body/link collisions are impossible because the middle is exterior. -/
theorem pieces_disjoint (data : PacketData I pkt B m D) (onB : On B E)
    (r : Routing (request (I := I) pkt) E B h len) {k j : ℕ} (hne : k ≠ j) :
    Disjoint (piece pkt r.paths k) (piece pkt r.paths j) := by
  have mixed (i t : I) : Disjoint i.val.edges (pathEdges (r.paths t)) :=
    (body_supply_disjoint data onB i).mono_right (r.valid t).edges
  simp only [piece, Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right, mem_members]
  intro t ht i hi
  have hn : i ≠ t := by rintro rfl; exact hne (hi.symm.trans ht)
  exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
    ⟨data.edge_disj i.prop t.prop (Subtype.val_injective.ne hn), mixed i t⟩,
    Finset.disjoint_union_right.mpr ⟨(mixed t i).symm, r.edge_disjoint hn⟩⟩

/-- Regrouping the exact bodies and links by the packet key loses no edges. -/
theorem union_pieces (pkt : Triple → ℕ) (p : I → List ℕ) :
    (I.image pkt).biUnion (piece pkt p) = I.biUnion Triple.edges ∪ usedEdges Finset.univ p := by
  ext e
  simp only [usedEdges, Finset.mem_union, Finset.mem_biUnion, mem_piece, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, _, i, _, hs | hu⟩
    · exact .inl ⟨i.val, i.prop, hs⟩
    · exact .inr ⟨i, hu⟩
  · rintro (⟨t, ht, he⟩ | ⟨i, he⟩)
    · exact ⟨pkt t, Finset.mem_image_of_mem pkt ht, ⟨t, ht⟩, rfl, .inl he⟩
    · exact ⟨pkt i.val, Finset.mem_image_of_mem pkt i.prop, i, rfl, .inr he⟩

end Packets

/-- Close each nonempty packet by one vertex-simple cycle, with the exact
used-edge ledger and restored expansion of the remaining supply. -/
theorem closePackets : CanClosePackets := by
  classical
  intro I pkt B E h s m D len data onB he hs bd
  obtain ⟨r⟩ := Route.route_indexed he hs bd (Packets.demand data)
  refine ⟨r.used, r.used_inside.trans (Finset.filter_subset ..), r.leftover, ?_⟩
  rw [← Packets.union_pieces pkt r.paths]
  exact Cover.of_disjoint_atoms _ _ (fun _ hk => Packets.piece_atom data r hk)
    (fun _ _ _ _ hn => Packets.pieces_disjoint data onB r hn)

end EG

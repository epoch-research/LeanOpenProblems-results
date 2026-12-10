import Submission.EG.ClosePacketRequests
import Submission.EG.ClosePacketWords

/-! # A simple cycle for each nonempty packet

A block is the exterior middle followed by the *whole* routed link. The
first edge in a block is `xᵢ-bᵢ`; the edge to the next block is `aⱼ-xⱼ`,
where `j` is the cyclic successor of `i`. Thus no port is written twice.
-/
namespace EG.Packets
open Route

variable {I : Finset Triple} {pkt : Triple → ℕ} {B : VSet} {E : Edges} {m D len : ℕ} {h : ℝ}

def block (p : I → List ℕ) (i : I) : List ℕ := i.val.x :: p i

noncomputable def cycleWord (pkt : Triple → ℕ) (p : I → List ℕ) (k : ℕ) : List ℕ :=
  (order I pkt k).flatMap (block p)

/-- Edges charged to this packet: exactly its triple bodies and its links. -/
def piece (pkt : Triple → ℕ) (p : I → List ℕ) (k : ℕ) : Edges :=
  (members I pkt k).biUnion fun i => i.val.edges ∪ pathEdges (p i)

@[simp] theorem mem_piece {p : I → List ℕ} {k : ℕ} {e : Edge} :
    e ∈ piece pkt p k ↔ ∃ i : I, pkt i.val = k ∧ (e ∈ i.val.edges ∨ e ∈ pathEdges (p i)) := by
  simp [piece]

variable (data : PacketData I pkt B m D) (r : Routing (request (I := I) pkt) E B h len)

section Simplicity
include data

private theorem misses_middle (i j : I) : i.val.x ∉ r.paths j := fun hv =>
  (data.vertex_ok _ i.prop).2.2.1 (Finset.sdiff_subset ((r.valid j).vertices (List.mem_toFinset.mpr hv)))

private theorem block_disjoint {i j : I} (hn : i ≠ j) (hk : pkt i.val = pkt j.val) :
    Disjoint (block r.paths i).toFinset (block r.paths j).toFinset := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  simp only [block, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hi hj
  rcases hi with rfl | hi
  · rcases hj with he | hj
    · exact hn (eq_of_vertex data hk (show i.val.x ∈ i.val.verts by simp [Triple.verts])
        (by rw [he]; simp [Triple.verts]))
    · exact misses_middle data r i j hj
  · rcases hj with rfl | hj
    · exact misses_middle data r j i hi
    · exact Finset.disjoint_left.mp (r.packet_disjoint hn hk) (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)

theorem cycleWord_nodup (k : ℕ) : (cycleWord pkt r.paths k).Nodup :=
  CyclicWord.nodup_flatMap (nodup_order I pkt k)
    (fun i _ => List.nodup_cons.mpr ⟨misses_middle data r i i, (r.valid i).simple⟩)
    (fun _ hi _ hj hn => block_disjoint data r hn ((mem_order.mp hi).trans (mem_order.mp hj).symm))

private theorem block_length (i : I) : 3 ≤ (block r.paths i).length := by
  obtain ⟨tl, ht⟩ := List.head?_eq_some_iff.mp (r.valid i).first
  have hn : tl ≠ [] := by
    intro hnil
    have he := (r.valid i).last
    rw [ht, hnil] at he
    exact ends_ne data i (Option.some.inj he)
  simp only [block, ht, List.length_cons]
  have := List.length_pos_iff.mpr hn
  omega

theorem cycleWord_length {k : ℕ} (hk : k ∈ I.image pkt) : 3 ≤ (cycleWord pkt r.paths k).length := by
  obtain ⟨t, ht, hkt⟩ := Finset.mem_image.mp hk
  have hm : (⟨t, ht⟩ : I) ∈ order I pkt k := mem_order.mpr hkt
  unfold cycleWord
  cases hl : order I pkt k with
  | nil => simp [hl] at hm
  | cons i is =>
    simpa only [List.flatMap_cons, List.length_append] using
      (block_length data r i).trans (Nat.le_add_right _ ((is.flatMap (block r.paths)).length))

end Simplicity

private theorem line_block (i : I) : line (block r.paths i) = s(i.val.x,i.val.b) :: line (r.paths i) := by
  obtain ⟨tl, ht⟩ := List.head?_eq_some_iff.mp (r.valid i).first
  rw [block, ht]; rfl

/-- Ordered ledger before forgetting the order of edges. -/
theorem ring_cycleWord (k : ℕ) :
    ring (cycleWord pkt r.paths k) = (order I pkt k).flatMap fun i =>
      s(i.val.x,i.val.b) :: (line (r.paths i) ++ [s((successor pkt i).val.a,(successor pkt i).val.x)]) := by
  unfold cycleWord
  rw [CyclicWord.ring_flatMap _ (nodup_order I pkt k) (block r.paths) (fun i => i.val.x) (fun i => (successor pkt i).val.a)
    (fun _ _ => rfl) (fun i _ => (List.getLast?_cons_of_ne_nil (r.valid i).nonempty).trans (r.valid i).last)]
  exact List.flatMap_congr fun i hi => by simp only [line_block, successor, mem_order.mp hi, List.cons_append]

/-- In particular the cycle uses every charged edge and no other edge. -/
theorem piece_eq_ring (k : ℕ) : piece pkt r.paths k = (ring (cycleWord pkt r.paths k)).toFinset := by
  ext e
  rw [List.mem_toFinset, ring_cycleWord r k]
  simp only [mem_piece, Triple.edges, Finset.mem_insert, Finset.mem_singleton, pathEdges, List.mem_toFinset,
    List.mem_flatMap, mem_order, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, hi, (he | he) | he⟩
    · obtain ⟨j, rfl⟩ := successor_surjective I pkt i
      exact ⟨j, (successor_key pkt j).symm.trans hi, .inr (.inr he)⟩
    · exact ⟨i, hi, .inl he⟩
    · exact ⟨i, hi, .inr (.inl he)⟩
  · rintro ⟨i, hi, he | he | he⟩
    · exact ⟨i, hi, .inl (.inr he)⟩
    · exact ⟨i, hi, .inr he⟩
    · exact ⟨successor pkt i, (successor_key pkt i).trans hi, .inl (.inl he)⟩

include data in
theorem piece_atom {k : ℕ} (hk : k ∈ I.image pkt) : Atom (piece pkt r.paths k) :=
  .inr ⟨cycleWord pkt r.paths k, cycleWord_nodup data r k, cycleWord_length data r hk, piece_eq_ring r k⟩

end EG.Packets

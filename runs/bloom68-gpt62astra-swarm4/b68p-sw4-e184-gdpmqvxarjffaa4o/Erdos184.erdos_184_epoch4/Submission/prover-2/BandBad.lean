import Submission.Cheap

/-! # Paying individually for packet edges incident to bad vertices -/

namespace EGApprox
open SimpleGraph Finset

universe u

open scoped Classical in
/-- Within disjoint packets of size at most `M`, all edges incident to a bad vertex
can be covered at a cost of at most `M` pieces per bad vertex. -/
theorem pay_bad_clients {V : Type u} [Fintype V] (G : SimpleGraph V)
    (T : Finset (Finset V)) (Bad : Finset V) (M : ℕ)
    (hd : (T : Set (Finset V)).PairwiseDisjoint id) (hs : ∀ Q ∈ T, Q.card ≤ M) :
    ∃ P : SimpleGraph V, P ≤ G ∧ Erdos184.CostLE P (M * Bad.card) ∧
      ∀ Q ∈ T, ∀ x ∈ Q, ∀ y ∈ Q, (x ∈ Bad ∨ y ∈ Bad) → G.Adj x y → P.Adj x y := by
  classical
  -- Take the unique packet containing `x`, or the empty set when there is none.
  let packet (x : V) : Finset V := if h : ∃ Q ∈ T, x ∈ Q then h.choose else ∅
  have hsize (x : V) : (packet x).card ≤ M := by
    dsimp only [packet]
    split
    next h => exact hs _ h.choose_spec.1
    next => simp
  have packet_eq {x : V} {Q : Finset V} (hQ : Q ∈ T) (hx : x ∈ Q) : packet x = Q := by
    have h : ∃ A ∈ T, x ∈ A := ⟨Q, hQ, hx⟩
    simp only [packet, dif_pos h]
    exact hd.elim_finset h.choose_spec.1 hQ x h.choose_spec.2 hx
  let star (x : V) : Finset (Sym2 V) := (packet x).image fun y ↦ s(x, y)
  let E := Bad.biUnion star
  let P := G ⊓ fromEdgeSet (E : Set (Sym2 V))
  have hsub : P.edgeSet ⊆ (E : Set (Sym2 V)) := by
    simpa only [le_fromEdgeSet_iff] using
      (show P ≤ fromEdgeSet (E : Set (Sym2 V)) from inf_le_right)
  refine ⟨P, inf_le_left, (Erdos184.costLE_single_edges' P).mono ?_, ?_⟩
  · refine (card_le_card (t := E) ?_).trans ?_
    · intro e he
      simp only [mem_edgeFinset] at he
      exact hsub he
    · rw [Nat.mul_comm]
      exact card_biUnion_le_card_mul Bad star M fun x _ ↦ card_image_le.trans (hsize x)
  · intro Q hQ x hx y hy hbad hxy
    have cover {a b : V} (ha : a ∈ Q) (hb : b ∈ Q) (hB : a ∈ Bad) (hab : G.Adj a b) :
        P.Adj a b :=
      ⟨hab, mem_biUnion.mpr
        ⟨a, hB, mem_image.mpr ⟨b, (packet_eq hQ ha).symm ▸ hb, rfl⟩⟩, hab.ne⟩
    rcases hbad with h | h
    · exact cover hx hy h hxy
    · exact (cover hy hx h hxy.symm).symm

end EGApprox

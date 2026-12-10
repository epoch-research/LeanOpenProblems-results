import Submission.Proof.PacketRepair

/-! Ordinary full-three models on all original vertices, with genuine isolate padding. -/
open Finset
open scoped BigOperators

namespace TripleCore
namespace GraphRepair
variable {V : Type*} [DecidableEq V]

/-- Partition a finite set into actual triples, leaving fewer than three vertices. -/
theorem partition_into_triples (s : Finset V) :
    ∃ Q : Finset (Finset V), (Q : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ T ∈ Q, T.card = 3 ∧ T ⊆ s) ∧ (s \ covered Q).card < 3 := by
  refine Finset.strongInductionOn s ?_
  intro s ih
  by_cases hs : s.card < 3
  · refine ⟨∅, ?_, by simp, ?_⟩
    · simp
    · simpa [covered] using hs
  · obtain ⟨T, ht, hcard⟩ := exists_subset_card_eq (show 3 ≤ s.card by omega)
    have hlt : s \ T ⊂ s := sdiff_ssubset ht (card_pos.mp (by omega))
    obtain ⟨Q, hdis, hQ, hrem⟩ := ih (s \ T) hlt
    have hdisT (U : Finset V) (hU : U ∈ Q) : Disjoint T U := by
      apply disjoint_left.mpr
      intro x hxT hxU
      exact (mem_sdiff.mp ((hQ U hU).2 hxU)).2 hxT
    refine ⟨insert T Q, ?_, ?_, ?_⟩
    · simpa only [coe_insert] using hdis.insert (fun U hU _ => hdisT U hU)
    · intro U hU
      rcases mem_insert.mp hU with rfl | hU
      · exact ⟨hcard, ht⟩
      · exact ⟨(hQ U hU).1, (hQ U hU).2.trans sdiff_subset⟩
    · have he : s \ covered (insert T Q) = (s \ T) \ covered Q := by
        ext x
        simp [covered, not_or, and_assoc]
      simpa only [he] using hrem
variable [Fintype V]

/-- Add only triples of original uncovered vertices. No new vertex is created. -/
theorem pad_packets {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3) :
    ∃ P' : Finset (Finset V), P ⊆ P' ∧ (P' : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ T ∈ P', T.card = 3) ∧ (uncovered P').card < 3 := by
  obtain ⟨Q, hQdis, hQ, hrem⟩ := partition_into_triples (uncovered P)
  refine ⟨P ∪ Q, subset_union_left, ?_, ?_, ?_⟩
  · simpa only [coe_union] using hdis.union hQdis (by
      intro T hT U hU _
      apply disjoint_left.mpr
      intro x hxT hxU
      exact (mem_sdiff.mp ((hQ U hU).2 hxU)).2 (mem_covered.mpr ⟨T, hT, hxT⟩))
  · intro T hT
    rcases mem_union.mp hT with hT | hT
    · exact hthree T hT
    · exact (hQ T hT).1
  · have he : uncovered (P ∪ Q) = uncovered P \ covered Q := by
      ext x
      simp only [uncovered, covered, union_biUnion, mem_sdiff, mem_univ, true_and, mem_union]
      tauto
    simpa only [he] using hrem

/-- Exactly the full-three property: all original vertices, disjoint actual triples,
less than three padding isolates, and only complete ordinary blocks. -/
def IsFullThree (Y : SimpleGraph V) [DecidableRel Y.Adj] : Prop :=
  ∃ P : Finset (Finset V), ∃ hdis : (P : Set (Finset V)).PairwiseDisjoint id,
    (∀ T ∈ P, T.card = 3) ∧ (uncovered P).card < 3 ∧ repair Y P hdis = Y

omit [Fintype V] in
/-- Every edge of the repair lies in a complete retained block of the repair. -/
theorem repair_idempotent (J : SimpleGraph V) [DecidableRel J.Adj] {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) :
    repair (repair J P hdis) P hdis = repair J P hdis := by
  apply le_antisymm (repair_le P hdis)
  intro x y hxy
  have hxy' := hxy
  obtain ⟨A, hA, B, hB, hx, hy, hne, _⟩ := hxy
  exact ⟨A, hA, B, hB, hx, hy, hne, retained_block_complete hdis hA hB hx hy hxy'⟩

omit [Fintype V] in
/-- Enlarging the packet family of an already repaired graph merely groups existing isolates. -/
theorem padded_repair_eq (J : SimpleGraph V) [DecidableRel J.Adj] {P P' : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (hdis' : (P' : Set (Finset V)).PairwiseDisjoint id) (hsub : P ⊆ P') :
    repair (repair J P hdis) P' hdis' = repair J P hdis := by
  apply le_antisymm (repair_le P' hdis')
  intro x y hxy
  have hxy' := hxy
  obtain ⟨A, hA, B, hB, hx, hy, hne, _⟩ := hxy
  exact ⟨A, hsub hA, B, hsub hB, hx, hy, hne, retained_block_complete hdis hA hB hx hy hxy'⟩

/-- The spanning repair is a full-three graph with original isolate padding. -/
theorem repair_isFullThree (J : SimpleGraph V) [DecidableRel J.Adj] {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3) :
    IsFullThree (repair J P hdis) := by
  obtain ⟨P', hsub, hdis', hthree', hrem⟩ := pad_packets hdis hthree
  exact ⟨P', hdis', hthree', hrem, padded_repair_eq J hdis hdis' hsub⟩

/-- Exact count of original vertices in a padded model. -/
theorem original_vertex_count {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3) :
    Fintype.card V = 3 * P.card + (uncovered P).card := by
  have hc : (covered P).card = 3 * P.card := by
    rw [covered, card_biUnion hdis]
    calc
      _ = ∑ _T ∈ P, 3 := sum_congr rfl hthree
      _ = _ := by simp [mul_comm]
  have hs := card_sdiff_add_card_eq_card (subset_univ (covered P))
  rw [card_univ, hc] at hs
  change (uncovered P).card + 3 * P.card = Fintype.card V at hs
  omega

theorem padding_remainder {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3)
    (hrem : (uncovered P).card < 3) : (uncovered P).card = Fintype.card V % 3 := by
  have hh := original_vertex_count hdis hthree
  omega

/-- Actual quotient of the retained selected blocks. -/
def quotient (J : SimpleGraph V) [DecidableRel J.Adj] (P : Finset (Finset V)) :
    SimpleGraph {T // T ∈ P} where
  Adj A B := A ≠ B ∧ CompleteBlock J A.val B.val
  symm := ⟨by intro A B h; exact ⟨h.1.symm, completeBlock_symm J h.2⟩⟩
  loopless := ⟨by intro A h; exact h.1 rfl⟩

instance (J : SimpleGraph V) [DecidableRel J.Adj] (P : Finset (Finset V)) :
    DecidableRel (quotient J P).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Each actual triple can be enumerated without changing the vertex set. -/
noncomputable def packetEnumeration {P : Finset (Finset V)} (hthree : ∀ T ∈ P, T.card = 3)
    (T : {T // T ∈ P}) : Fin 3 ≃ {x // x ∈ T.val} :=
  (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hthree T.val T.property)).symm

/-- A globally injective ordinary packet coordinate map; there are no reused clones. -/
noncomputable def packetEmbedding {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3) :
    ({T // T ∈ P} × Fin 3) ↪ V where
  toFun p := (packetEnumeration hthree p.1 p.2).val
  inj' := by
    rintro ⟨T,i⟩ ⟨U,j⟩ he
    have ht := (packetEnumeration hthree T i).property
    have hu := (packetEnumeration hthree U j).property
    change (packetEnumeration hthree T i).val = (packetEnumeration hthree U j).val at he
    have hu' : (packetEnumeration hthree T i).val ∈ U.val := by rw [he]; exact hu
    have hTU : T = U := Subtype.ext (packet_eq_of_mem hdis T.property U.property ht hu')
    subst U
    have hij := (packetEnumeration hthree T).injective (Subtype.ext he)
    exact Prod.ext rfl hij

omit [Fintype V] in
@[simp] theorem packetEmbedding_mem {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3)
    (T : {T // T ∈ P}) (i : Fin 3) : packetEmbedding hdis hthree (T,i) ∈ T.val :=
  (packetEnumeration hthree T i).property

omit [Fintype V] in
theorem packetEmbedding_surjective {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3)
    (T : {T // T ∈ P}) {x : V} (hx : x ∈ T.val) :
    ∃ i : Fin 3, packetEmbedding hdis hthree (T,i) = x := by
  obtain ⟨i, hi⟩ := (packetEnumeration hthree T).surjective ⟨x,hx⟩
  exact ⟨i, congrArg Subtype.val hi⟩

omit [Fintype V] in
/-- Ordinary, globally injective full 3×3 edge blocks in actual coordinates. -/
theorem quotient_adj_iff (J : SimpleGraph V) [DecidableRel J.Adj] {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3)
    (A B : {T // T ∈ P}) (i j : Fin 3) :
    (quotient J P).Adj A B ↔ (repair J P hdis).Adj
      (packetEmbedding hdis hthree (A,i)) (packetEmbedding hdis hthree (B,j)) := by
  rw [repair_iff hdis A.property B.property (packetEmbedding_mem hdis hthree A i)
    (packetEmbedding_mem hdis hthree B j)]
  change (_ ∧ _) ↔ (_ ∧ _)
  simp only [ne_eq, Subtype.ext_iff]

end GraphRepair
end TripleCore

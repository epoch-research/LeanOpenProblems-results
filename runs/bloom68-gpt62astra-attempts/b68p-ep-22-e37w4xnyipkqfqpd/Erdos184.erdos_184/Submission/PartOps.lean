import Submission.Basic

/-! # Elementary operations on edge partitions

These operations concern unordered edge *sets* and their budgets. They do not need
`On` or finiteness of the ambient vertex type.
-/

namespace EG.Parts

open Finset

variable {V : Type*} [DecidableEq V] {E F P : Edges V} {a b k : ℝ}

/-- A partition may be used with any larger budget. -/
theorem mono (h : Parts E a) (hab : a ≤ b) : Parts E b := by
  obtain ⟨D, hg, hd, hu, hc⟩ := h
  exact ⟨D, hg, hd, hu, hc.trans hab⟩

/-- No parts are needed for the empty edge set. -/
theorem empty : Parts (∅ : Edges V) 0 :=
  ⟨∅, by simp, by simp, by simp, by simp⟩

/-- Combine partitions on edge-disjoint inputs, adding their budgets. -/
theorem union (hd : Disjoint E F) (he : Parts E a) (hf : Parts F b) :
    Parts (E ∪ F) (a + b) := by
  classical
  obtain ⟨D, gD, pD, rfl, cD⟩ := he
  obtain ⟨T, gT, pT, rfl, cT⟩ := hf
  refine ⟨D ∪ T, fun Q hQ => (mem_union.mp hQ).elim (gD Q) (gT Q), ?_, union_biUnion .., ?_⟩
  · rw [coe_union]
    exact pD.union pT (fun _ hQ _ hR _ =>
      hd.mono (subset_biUnion_of_mem id hQ) (subset_biUnion_of_mem id hR))
  · exact (Nat.cast_le.mpr (card_union_le D T)).trans <| by
      simpa only [Nat.cast_add] using add_le_add cD cT

/-- One good piece is already a partition. -/
theorem single (hP : Good P) : Parts P 1 :=
  ⟨{P}, by simpa using hP, by simp, by simp, by simp⟩

/-- Reinsert a removed good piece, paying one on top of the remainder's cost. -/
theorem of_sdiff (hP : Good P) (hPE : P ⊆ E) (h : Parts (E \ P) k) : Parts E (k + 1) := by
  simpa only [sdiff_union_of_subset hPE] using Parts.union sdiff_disjoint h (single hP)

/-- Special case of peeling a good piece: remove just one edge. -/
theorem of_erase {e : Sym2 V} (he : e ∈ E) (h : Parts (E.erase e) k) : Parts E (k + 1) :=
  of_sdiff (P := {e}) (.inl (card_singleton _)) (singleton_subset_iff.mpr he)
    (by simpa only [sdiff_singleton_eq_erase] using h)

/-- In the other direction, deleting a *member* of a specified partition saves one part. -/
theorem sdiff_member {D : Finset (Edges V)} (hg : ∀ Q ∈ D, Good Q)
    (hd : (D : Set (Edges V)).PairwiseDisjoint id) (hP : P ∈ D) :
    Parts (D.biUnion id \ P) ((D.card : ℝ) - 1) := by
  classical
  refine ⟨D.erase P, fun Q hQ => hg Q (mem_of_mem_erase hQ), hd.subset (erase_subset P D), ?_, ?_⟩
  · ext e
    simp only [mem_biUnion, id_eq, mem_erase, mem_sdiff]
    constructor
    · rintro ⟨Q, ⟨hQP, hQD⟩, heQ⟩
      exact ⟨⟨Q, hQD, heQ⟩, Finset.disjoint_left.mp (hd hQD hP hQP) heQ⟩
    · rintro ⟨⟨Q, hQD, heQ⟩, hne⟩
      exact ⟨Q, ⟨fun heq => hne (heq ▸ heQ), hQD⟩, heQ⟩
  · have hc : ((D.erase P).card : ℝ) + 1 = D.card := by exact_mod_cast card_erase_add_one hP
    linarith

/-- The partition into individual edges; no loop-freeness condition is needed. -/
theorem singles (E : Edges V) : Parts E (E.card : ℝ) := by
  induction E using Finset.induction_on with
  | empty => simpa using (Parts.empty (V := V))
  | insert e E he ih =>
    simpa [he, add_comm] using
      Parts.union (disjoint_singleton_left.mpr he) (single (.inl (card_singleton e))) ih

/-- Combine an indexed family of edge-disjoint graphs and their respective budgets. -/
theorem biUnion {ι : Type*} (I : Finset ι) (E : ι → Edges V) (k : ι → ℝ)
    (hd : (I : Set ι).PairwiseDisjoint E) (h : ∀ i ∈ I, Parts (E i) (k i)) :
    Parts (I.biUnion E) (∑ i ∈ I, k i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Parts.empty (V := V))
  | insert i I hi ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem hi] at hd
    rw [forall_mem_insert] at h
    rw [biUnion_insert, sum_insert hi]
    exact Parts.union ((disjoint_biUnion_right ..).mpr hd.2) h.1 (ih hd.1 h.2)

end EG.Parts

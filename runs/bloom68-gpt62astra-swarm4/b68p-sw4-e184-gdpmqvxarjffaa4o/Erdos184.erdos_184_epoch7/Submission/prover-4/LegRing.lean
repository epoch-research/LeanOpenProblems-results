import Submission.LegTypes

/-!
# Alternating a matching into a cyclic batch

The enumeration of the matching is arbitrary. Reversing its odd positions
makes the labels agree across every joint, including the last-to-first joint.
The enumeration preserves the exact real edge set and endpoint incidence counts.
-/

open Finset SimpleGraph

namespace EG.Low

universe u v
variable {V : Type u} {K : Type v} {G : SimpleGraph V} {S L : Finset V}

open scoped Classical in
/-- Any nonempty even matching of identically ordered tag pairs gives one batch. -/
theorem exists_batch_of_even (T : Finset (Leg V)) (tag : V → K) {a c : K}
    (hpos : T.Nonempty) (heven : T.card % 2 = 0)
    (hv : ∀ j ∈ T, j.Valid G S L) (hf : Set.PairwiseDisjoint (T : Set (Leg V)) Leg.foot)
    (htag : ∀ j ∈ T, tag j.a = a ∧ tag j.c = c) :
    ∃ b : Batch V, b.Valid G S L tag ∧ b.count = T.card ∧ b.edges = T.biUnion Leg.edges ∧
      ∀ x, (univ.filter fun i : Fin b.count ↦ (b.leg i).a = x ∨ (b.leg i).c = x).card =
        (T.filter fun j ↦ j.a = x ∨ j.c = x).card := by
  classical
  let f := T.equivFin.symm
  let flipAt (i : Fin T.card) : Leg V := if i.val % 2 = 0 then (f i).val else (f i).val.flip
  let B : Batch V := ⟨T.card, card_pos.mpr hpos, flipAt⟩
  have valid (i : Fin B.count) : (B.leg i).Valid G S L := by
    change (flipAt i).Valid ..
    dsimp only [flipAt]; split
    · exact hv _ (f i).property
    · exact (hv _ (f i).property).flip
  have foot (i : Fin B.count) : (B.leg i).foot = (f i).val.foot := by
    change (flipAt i).foot = _
    dsimp only [flipAt]; split <;> simp
  have edges (i : Fin B.count) : (B.leg i).edges = (f i).val.edges := by
    change (flipAt i).edges = _
    dsimp only [flipAt]; split <;> simp
  have tags (i : Fin B.count) :
      tag (B.leg i).a = (if i.val % 2 = 0 then a else c) ∧
      tag (B.leg i).c = (if i.val % 2 = 0 then c else a) := by
    obtain ⟨ha, hc⟩ := htag _ (f i).property
    by_cases h : i.val % 2 = 0 <;> simp [B, flipAt, h, ha, hc]
  have flipNext (i : Fin B.count) : (B.next i).val % 2 = 0 ↔ ¬ i.val % 2 = 0 := by
    change ((i.val + 1) % T.card) % 2 = 0 ↔ _
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero heven)]
    omega
  have ends (x : V) (i : Fin B.count) :
      ((B.leg i).a = x ∨ (B.leg i).c = x) ↔ (f i).val.a = x ∨ (f i).val.c = x := by
    change ((flipAt i).a = x ∨ (flipAt i).c = x) ↔ _
    dsimp only [flipAt]; split <;> simp [or_comm]
  refine ⟨B, ⟨valid, ?_, ?_⟩, rfl, ?_, ?_⟩
  · intro i j hij
    rw [foot, foot]
    exact hf (f i).property (f j).property (fun eq ↦ hij (f.injective (Subtype.ext eq)))
  · intro i
    rw [(tags i).2, (tags (B.next i)).1]
    by_cases h : i.val % 2 = 0 <;> simp [flipNext, h]
  · ext e
    simp only [Batch.edges, mem_biUnion, mem_univ, true_and, edges]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, (f i).property, hi⟩
    · rintro ⟨j, hj, he⟩
      exact ⟨f.symm ⟨j,hj⟩, by simpa only [Equiv.apply_symm_apply] using he⟩
  · intro x
    apply card_nbij (fun i ↦ (f i).val)
    · intro i hi
      exact mem_filter.mpr ⟨(f i).property, (ends _ _).mp (mem_filter.mp hi).2⟩
    · intro i _ j _ eq
      exact f.injective (Subtype.ext eq)
    · intro j hj
      obtain ⟨hjT, hx⟩ := mem_filter.mp hj
      refine ⟨f.symm ⟨j,hjT⟩, mem_filter.mpr ⟨mem_univ _, (ends _ _).mpr ?_⟩, ?_⟩
      · simpa only [Equiv.apply_symm_apply] using hx
      · simp

end EG.Low

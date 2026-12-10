import Submission.EG184.Pure184Color

/-! Even chunks in conflict-free color classes; at most one unpaid object per class. -/
open scoped Classical
namespace EG184Work.Pure184

variable {A C : Type*}

/-- The recursive full chunks are charged by their size, not per palette slot. -/
theorem chunks (s : Finset A) {B : ℕ} (hB : 0 < B) :
    ∃ (D : Finset (Finset A)) (L : Finset A),
      (D : Set (Finset A)).PairwiseDisjoint id ∧ D.biUnion id ∪ L = s ∧
      (∀ U ∈ D, U.card ≠ 0 ∧ 2 ∣ U.card ∧ U.card ≤ 2*B) ∧
      L.card ≤ 1 ∧ D.card ≤ s.card/B+1 := by
  classical
  by_cases large : 2*B ≤ s.card
  · obtain ⟨U,hU,hc⟩ := Finset.exists_subset_card_eq large
    have hpos : U.Nonempty := Finset.card_pos.mp (by omega)
    have lt := Finset.card_lt_card (Finset.sdiff_ssubset hU hpos)
    obtain ⟨D,L,hd,cov,good,hL,hD⟩ := chunks (s \ U) hB
    have dis {P} (hp : P ∈ D) : Disjoint U P := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      have hm : a ∈ D.biUnion id ∪ L := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨P,hp,hb⟩)
      exact (Finset.mem_sdiff.mp (cov ▸ hm : a ∈ s \ U)).2 ha
    refine ⟨insert U D,L,?_,?_,?_,hL,?_⟩
    · rw [Finset.coe_insert,Set.pairwiseDisjoint_insert]; exact ⟨hd,fun _ hp _ ↦ dis hp⟩
    · rw [Finset.biUnion_insert,id_eq,Finset.union_assoc,cov,Finset.union_sdiff_of_subset hU]
    · intro P hp; rcases Finset.mem_insert.mp hp with rfl|hp
      · rw [hc]; exact ⟨by omega,dvd_mul_right ..,le_rfl⟩
      · exact good P hp
    · have hcard : s.card = (s \ U).card + 2*B := by rw [Finset.card_sdiff_of_subset hU,hc]; omega
      rw [hcard,Nat.add_mul_div_right _ _ hB]
      have := Finset.card_insert_le U D; omega
  · obtain ⟨U,hU,hc⟩ := Finset.exists_subset_card_eq (show 2*(s.card/2) ≤ s.card by omega)
    have hL : (s \ U).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hU,hc]; omega
    by_cases h0 : U.card = 0
    · have hz : (s \ U) = s := by simp [Finset.card_eq_zero.mp h0]
      exact ⟨∅,s,by simp,by simp,by simp,hz ▸ hL,by simp⟩
    · refine ⟨{U},s \ U,by simp,?_,?_,hL,by simp⟩
      · simp [Finset.union_sdiff_of_subset hU]
      · intro P hP; obtain rfl := Finset.mem_singleton.mp hP
        exact ⟨h0,hc ▸ dvd_mul_right ..,by omega⟩
termination_by s.card

/-- A colored finite type, partitioned over the whole palette. -/
theorem colored_chunks [Fintype A] [Fintype C] (f : A → C) {B : ℕ} (hB : 0 < B) :
    ∃ (D : Finset (Finset A)) (L : Finset A),
      (D : Set (Finset A)).PairwiseDisjoint id ∧ D.biUnion id ∪ L = Finset.univ ∧
      (∀ U ∈ D, (U.card ≠ 0 ∧ 2 ∣ U.card ∧ U.card ≤ 2*B) ∧ ∃ c, ∀ a ∈ U, f a = c) ∧
      L.card ≤ Fintype.card C ∧ D.card ≤ Fintype.card A / B + Fintype.card C := by
  classical
  let s (c : C) := Finset.univ.filter (f · = c)
  choose d l hd cov good hl hdc using fun c ↦ chunks (s c) hB
  have own (c) {U a} (hU : U ∈ d c) (ha : a ∈ U) : f a = c := by
    have hm : a ∈ (d c).biUnion id ∪ l c := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨U,hU,ha⟩)
    exact (Finset.mem_filter.mp (cov c ▸ hm : a ∈ s c)).2
  refine ⟨Finset.univ.biUnion d,Finset.univ.biUnion l,?_,?_,?_,?_,?_⟩
  · intro U hU P hP hn
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hU
    obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hP
    by_cases eq : c = e
    · subst e; exact hd c hc he hn
    · exact Finset.disjoint_left.mpr fun a ha hb ↦ eq ((own c hc ha).symm.trans (own e he hb))
  · apply Finset.eq_univ_of_forall
    intro a; have hm : a ∈ s (f a) := by simp [s]
    rw [←cov] at hm
    rcases Finset.mem_union.mp hm with h|h
    · obtain ⟨U,hu,ha⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨U,Finset.mem_biUnion.mpr ⟨f a,Finset.mem_univ _,hu⟩,ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f a,Finset.mem_univ _,h⟩)
  · intro U hu; obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hu
    exact ⟨good c U hc,c,fun _ ha ↦ own c hc ha⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun c _ ↦ hl c)).trans_eq (by simp))
  · have mass : ∑ c, (s c).card = Fintype.card A := (Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ) (t := Finset.univ) (f := f) (by simp)).symm
    have div : ∑ c, (s c).card / B ≤ Fintype.card A / B := by
      apply (Nat.le_div_iff_mul_le hB).mpr
      rw [Finset.sum_mul,←mass]; apply Finset.sum_le_sum; exact fun c _ ↦ Nat.div_mul_le_self ..
    apply Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun c _ ↦ hdc c)).trans ?_)
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using
      (Nat.add_le_add_right div (Fintype.card C))

end EG184Work.Pure184

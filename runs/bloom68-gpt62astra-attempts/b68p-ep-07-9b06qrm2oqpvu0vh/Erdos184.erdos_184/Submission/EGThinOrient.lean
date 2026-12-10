import Submission.EGPortOrient

/-! # A variable-size version of the port orientation lemma

Partition each request into disjoint equal-size requests. Frequency does not
increase. This wrapper uses only the already proved `EG.Port.orient`.
-/

namespace EG.Thin
open Finset

variable {I R : Type*} [DecidableEq I] [DecidableEq R]

private theorem chunks (S : Finset I) (m : ℕ) (hm : 0 < m) :
    ∃ W : Finset (Finset I), (∀ U ∈ W, U ⊆ S ∧ U.card = m) ∧
      (∀ U ∈ W, ∀ V ∈ W, U ≠ V → Disjoint U V) ∧ S.card < m*(W.card+1) := by
  classical
  by_cases h : m ≤ S.card
  · obtain ⟨U,hU,hc⟩ := exists_subset_card_eq h
    have hsd := card_sdiff_add_card_eq_card hU
    obtain ⟨W,hw,hd,hn⟩ := chunks (S\U) m hm
    have sep (V : Finset I) (hV : V ∈ W) : Disjoint U V :=
      disjoint_left.mpr (fun _ hu hv ↦ (mem_sdiff.mp ((hw V hV).1 hv)).2 hu)
    have hnot : U ∉ W := fun hu ↦ by have := disjoint_self.mp (sep U hu); simp_all
    refine ⟨insert U W, ?_, ?_, ?_⟩
    · intro V hV; rcases mem_insert.mp hV with rfl | hV
      · exact ⟨hU,hc⟩
      · exact ⟨(hw V hV).1.trans sdiff_subset,(hw V hV).2⟩
    · intro V hV T hT ne; rcases mem_insert.mp hV with hVU | hVW <;> rcases mem_insert.mp hT with hTU | hTW
      · exact False.elim (ne (hVU.trans hTU.symm))
      · exact hVU ▸ sep _ hTW
      · exact hTU ▸ (sep _ hVW).symm
      · exact hd _ hVW _ hTW ne
    · rw [card_insert_of_notMem hnot, Nat.mul_add, Nat.mul_one]; omega
  · exact ⟨∅, by simp, by simp, by simpa using lt_of_not_ge h⟩
termination_by S.card
decreasing_by omega

/-- One sign assignment satisfies a fixed fraction of every sufficiently large request. -/
theorem orient_fraction (X : Finset I) (J : Finset R) (W A : R → Finset I)
    (t f : ℕ) (ht : 0<t) (hf : 0<f) (hnum : 4*(8*t*f) ≤ 4^t)
    (hW : ∀ r ∈ J, W r ⊆ X) (hbig : ∀ r ∈ J, 16*t ≤ (W r).card)
    (hfreq : ∀ p ∈ X, (J.filter fun r ↦ p ∈ W r).card ≤ f) :
    ∃ z ⊆ X, ∀ r ∈ J, (W r).card ≤ 16*(Port.matchesOn (W r) (A r) z).card := by
  classical
  choose blocks hblock hdis hn using fun r ↦ chunks (W r) (8*t) (by omega)
  let J' := J.sigma (α := fun _ ↦ Finset I) blocks
  have mem' (a : (r : R) × Finset I) (ha : a ∈ J') := mem_sigma.mp ha
  obtain ⟨z,hzX,hz⟩ := Port.orient X J' (fun a ↦ a.2) (fun a ↦ A a.1) t f ht hf hnum
    (fun a ha ↦ (hblock a.1 a.2 (mem' a ha).2).1.trans (hW _ (mem' a ha).1))
    (fun a ha ↦ (hblock a.1 a.2 (mem' a ha).2).2) (by
      intro p hp; apply le_trans _ (hfreq p hp)
      apply card_le_card_of_injOn Sigma.fst
      · intro a ha; obtain ⟨ha,hp'⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨(mem' a ha).1, (hblock _ _ (mem' a ha).2).1 hp'⟩
      · rintro ⟨r,U⟩ hU ⟨r',V⟩ hV he; change r = r' at he; subst r'
        obtain ⟨hU,hpU⟩ := mem_filter.mp hU; obtain ⟨hV,hpV⟩ := mem_filter.mp hV
        by_contra ne; exact disjoint_left.mp (hdis r U (mem' _ hU).2 V (mem' _ hV).2
          (fun eq ↦ ne (congrArg (Sigma.mk r) eq))) hpU hpV)
  refine ⟨z,hzX,fun r hr ↦ ?_⟩
  let g := fun U ↦ Port.matchesOn U (A r) z
  have hg (U : Finset I) : g U ⊆ U := filter_subset ..
  have hd : (↑(blocks r) : Set (Finset I)).PairwiseDisjoint g := by
    intro U hu V hv ne; exact (hdis r U hu V hv ne).mono (hg U) (hg V)
  have hsub : (blocks r).biUnion g ⊆ Port.matchesOn (W r) (A r) z := by
    intro p hp; obtain ⟨U,hU,hp'⟩ := mem_biUnion.mp hp
    exact mem_filter.mpr ⟨(hblock r U hU).1 ((hg U) hp'), (mem_filter.mp hp').2⟩
  have hs : t*(blocks r).card ≤ (Port.matchesOn (W r) (A r) z).card := calc
    _ = ∑ _U ∈ blocks r, t := by simp [mul_comm]
    _ ≤ ∑ U ∈ blocks r, (g U).card := sum_le_sum fun U hU ↦ hz ⟨r,U⟩ (mem_sigma.mpr ⟨hr,hU⟩)
    _ = _ := (card_biUnion hd).symm
    _ ≤ _ := card_le_card hsub
  have h := hn r; have hb := hbig r hr
  rw [Nat.mul_add, Nat.mul_one] at h; nlinarith

end EG.Thin

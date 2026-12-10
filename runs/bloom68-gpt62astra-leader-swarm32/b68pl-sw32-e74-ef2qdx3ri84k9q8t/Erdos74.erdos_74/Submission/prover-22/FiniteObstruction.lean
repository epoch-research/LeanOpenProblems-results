import FormalConjecturesUtil

/-!
# Finite obstructions to small transversals

For a family of sets of size at most `L`, the absence of a transversal of at
most `t` elements is certified by a bounded finite subfamily. The number of
members needed is `(L + 1) ^ t`: pick one member `w`, and for each possible
mark in `w` recurse in the subfamily which avoids the mark.
-/

namespace Erdos74

private theorem finite_obstruction_aux {W E : Type*}
    (b : W → Finset E) (L : ℕ) (hs : ∀ w, (b w).card ≤ L) (t : ℕ) (A : Set W)
    (bad : ¬∃ T : Finset E, T.card ≤ t ∧ ∀ w ∈ A, ∃ e ∈ b w, e ∈ T) :
    ∃ F : Finset W, (↑F : Set W) ⊆ A ∧ F.card ≤ (L + 1) ^ t ∧
      ¬∃ T : Finset E, T.card ≤ t ∧ ∀ w ∈ F, ∃ e ∈ b w, e ∈ T := by
  classical
  obtain ⟨w, hw⟩ : A.Nonempty := by
    by_contra! h
    exact bad ⟨∅, by simp, fun w hw => (Set.notMem_empty w (h ▸ hw)).elim⟩
  induction t generalizing A w with
  | zero =>
    refine ⟨{w}, by simpa, by simp, ?_⟩
    rintro ⟨T, hT, h⟩
    obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
    simpa using h w (by simp)
  | succ t ih =>
    have branch (e : E) : ∃ F : Finset W,
        (↑F : Set W) ⊆ {u ∈ A | e ∉ b u} ∧ F.card ≤ (L+1)^t ∧
          ¬∃ T : Finset E, T.card ≤ t ∧ ∀ u ∈ F, ∃ i ∈ b u, i ∈ T := by
      have hbad : ¬∃ T : Finset E, T.card ≤ t ∧
          ∀ u ∈ {u ∈ A | e ∉ b u}, ∃ i ∈ b u, i ∈ T := by
        rintro ⟨T, hcard, hh⟩
        apply bad
        refine ⟨insert e T, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
        intro u hu
        by_cases he : e ∈ b u
        · exact ⟨e, he, Finset.mem_insert_self _ _⟩
        · obtain ⟨i, hbi, hiT⟩ := hh u ⟨hu, he⟩
          exact ⟨i, hbi, Finset.mem_insert_of_mem hiT⟩
      have hne : ({u ∈ A | e ∉ b u} : Set W).Nonempty := by
        by_contra! h
        exact hbad ⟨∅, by simp, fun u hu => (Set.notMem_empty u (h ▸ hu)).elim⟩
      exact ih _ hbad _ hne.choose_spec
    choose Fs hFs hsize hbad using branch
    refine ⟨insert w ((b w).biUnion Fs), ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hb
      · exact hw
      · obtain ⟨e, _, hu'⟩ := Finset.mem_biUnion.mp hb
        exact (hFs e hu').1
    · calc
        _ ≤ ((b w).biUnion Fs).card + 1 := Finset.card_insert_le _ _
        _ ≤ (b w).card * ((L+1)^t) + 1 := by
          gcongr
          exact Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => hsize e)
        _ ≤ L * ((L+1)^t) + ((L+1)^t) := by gcongr; exacts [hs w, Nat.one_le_pow _ _ (by omega)]
        _ = (L+1)^(t+1) := by ring
    · rintro ⟨T, hcard, hh⟩
      obtain ⟨e, he, hem⟩ := hh w (Finset.mem_insert_self _ _)
      apply hbad e
      refine ⟨T.erase e, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hem]; omega
      · intro u hu
        have emit : u ∈ insert w ((b w).biUnion Fs) :=
          Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, he, hu⟩)
        obtain ⟨i, hbi, hiT⟩ := hh u emit
        refine ⟨i, hbi, Finset.mem_erase.mpr ⟨?_, hiT⟩⟩
        rintro rfl
        exact (hFs i hu).2 hbi

/-- Finding a small transversal only needs to be tested on bounded subfamilies. -/
theorem smallHitter {W E : Type*}
    (edges : W → Finset E) (L t : ℕ) (hL : ∀ w, (edges w).card ≤ L)
    (good : ∀ F : Finset W, F.card ≤ (L+1)^(t+1) →
        ∃ T : Finset E, T.card ≤ t ∧ ∀ w ∈ F, ∃ e ∈ edges w, e ∈ T) :
    ∃ T : Finset E, T.card ≤ t ∧ ∀ w, ∃ e ∈ edges w, e ∈ T := by
  by_contra h
  obtain ⟨F, -, hc, ha⟩ := finite_obstruction_aux edges L hL t Set.univ (by simpa using h)
  apply ha (good F (hc.trans ?_))
  exact (Nat.pow_le_pow_right (by omega : 0 < L+1) (by omega))

end Erdos74

import Submission.Erdos548StarRank

/-! Greedy extraction of distinct labeled vertices from finite rank bounds.
This is an auxiliary finite-set lemma. -/
open Finset
open scoped Classical
namespace Erdos548StarRankGreedy
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- If the i-th eligible set contains more than i vertices, choose distinct
representatives for all p indices. No nesting assumption is needed. -/
theorem ordered_rank_selection {A : Type} [DecidableEq A]
    (S : Finset A) (d : A → ℕ) (p : ℕ) (threshold : ℕ → ℕ) (default : A)
    (hrank : ∀ i < p, i < (S.filter fun a => threshold i < d a).card) :
    ∃ f : ℕ → A, (∀ i < p, f i ∈ S ∧ threshold i < d (f i)) ∧
      (∀ i j, i < p → j < p → f i = f j → i = j) := by
  classical
  have aux : ∀ m, m ≤ p → ∃ f : ℕ → A,
      (∀ i < m, f i ∈ S ∧ threshold i < d (f i)) ∧
      (∀ i j, i < m → j < m → f i = f j → i = j) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ => default,by intro i hi; omega,by intro i j hi; omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨f,hf,hfinj⟩ := ih (by omega)
      let N : Finset A := S.filter fun a => threshold m < d a
      let used : Finset A := (Finset.range m).image f
      have hN : m < N.card := hrank m (by omega)
      have hused : used.card ≤ m := by
        have hh := Finset.card_image_le (s := Finset.range m) (f := f)
        simpa [used] using hh
      have hOcc : (N.filter fun a => a ∈ used).card ≤ used.card := by
        apply Finset.card_le_card
        intro a ha
        exact (Finset.mem_filter.mp ha).2
      have hlt : (N.filter fun a => a ∈ used).card < N.card := by omega
      obtain ⟨w,hwN,hwOcc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hwS : w ∈ S := (Finset.mem_filter.mp hwN).1
      have hwd : threshold m < d w := (Finset.mem_filter.mp hwN).2
      have hwfree : ∀ i < m, f i ≠ w := by
        intro i hi heq
        apply hwOcc
        apply Finset.mem_filter.mpr
        refine ⟨hwN,?_⟩
        exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,heq⟩
      let f' := Function.update f m w
      have hfold (i : ℕ) (hi : i < m) : f' i = f i := by
        change Function.update f m w i = f i
        exact Function.update_of_ne (show i ≠ m by omega) w f
      have hfnew : f' m = w := Function.update_self m w f
      refine ⟨f',?_,?_⟩
      · intro i hi
        by_cases hie : i = m
        · subst i; rw [hfnew]; exact ⟨hwS,hwd⟩
        · rw [hfold i (by omega)]; exact hf i (by omega)
      · intro i j hi hj heq
        by_cases hie : i = m
        · subst i
          by_cases hje : j = m
          · exact hje.symm
          · rw [hfnew,hfold j (by omega)] at heq
            exact (hwfree j (by omega) heq.symm).elim
        · by_cases hje : j = m
          · subst j
            rw [hfold i (by omega),hfnew] at heq
            exact (hwfree i (by omega) heq).elim
          · rw [hfold i (by omega),hfold j (by omega)] at heq
            exact hfinj i j (by omega) (by omega) heq
  exact aux p (le_refl p)

#print axioms ordered_rank_selection
end Erdos548StarRankGreedy

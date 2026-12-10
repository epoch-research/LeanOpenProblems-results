import Submission.Proof.W31.Paths

/-! # Antichain budgets in the finite passed-path tree -/

namespace Budget18

open Finset Pass31

/-- If the children of each passed path spend at most its budget, the total budget
on a prefix antichain of passed paths is at most the root budget. -/
theorem sum_antichain_le_root (s : Pass31.State) (F : List ℕ → ℝ)
    (hnonneg : ∀ ps ∈ s.paths, 0 ≤ F ps)
    (hcharge : ∀ ps ∈ s.paths, ∑ p ∈ (endState s ps).kids, F (ps ++ [p]) ≤ F ps)
    (T : Finset (List ℕ)) (hT : T ⊆ s.paths)
    (hanti : IsAntichain List.IsPrefix (T : Set (List ℕ))) :
    ∑ ps ∈ T, F ps ≤ F [] := by
  classical
  by_cases hempty : T = ∅
  · simpa only [hempty, sum_empty] using hnonneg [] (nil_mem_paths s)
  by_cases hroot : [] ∈ T
  · have hsingle : T = {[]} := eq_singleton_iff_unique_mem.mpr
      ⟨hroot, fun _ hps => (hanti.eq hroot hps List.nil_prefix).symm⟩
    simp [hsingle]
  calc
    ∑ ps ∈ T, F ps = ∑ ps ∈ s.paths, if ps ∈ T then F ps else 0 := by
      rw [← sum_filter, filter_mem_eq_of_subset hT]
    _ = ∑ p ∈ s.kids, ∑ qs ∈ (s.child p).paths.filter (fun qs => p :: qs ∈ T),
          F (p :: qs) := by
      rw [sum_paths]
      simp only [hroot, if_false, zero_add, sum_filter]
    _ ≤ ∑ p ∈ s.kids, F [p] := by
      apply sum_le_sum
      intro p hp
      apply sum_antichain_le_root (s.child p) (fun qs => F (p :: qs))
      · intro qs hqs
        exact hnonneg (p :: qs) (cons_mem_paths.mpr ⟨hp, hqs⟩)
      · intro qs hqs
        exact hcharge (p :: qs) (cons_mem_paths.mpr ⟨hp, hqs⟩)
      · exact filter_subset ..
      · intro a ha b hb hne hab
        exact hanti (mem_filter.mp ha).2 (mem_filter.mp hb).2
          (fun he => hne (List.cons.inj he).2) ((List.prefix_cons_inj p).mpr hab)
    _ ≤ F [] := hcharge [] (nil_mem_paths s)
termination_by s.w
decreasing_by exact (mem_kids.mp hp).1

/-- Counting all passed suffixes below each antichain member counts at most
as many nodes as there are in the whole passed-path tree. -/
theorem sum_subtree_card_le (s : Pass31.State) (T : Finset (List ℕ))
    (hT : T ⊆ s.paths) (hanti : IsAntichain List.IsPrefix (T : Set (List ℕ))) :
    ∑ ps ∈ T, (endState s ps).paths.card ≤ s.paths.card := by
  have hcharge (ps : List ℕ) :
      ∑ p ∈ (endState s ps).kids, (endState s (ps ++ [p])).paths.card ≤
        (endState s ps).paths.card := by
    simp only [endState_append, endState_cons, endState_nil]
    rw [paths_card (endState s ps)]
    exact Nat.le_add_left ..
  have h := sum_antichain_le_root s (fun ps => ((endState s ps).paths.card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (fun ps _ => by exact_mod_cast hcharge ps) T hT hanti
  exact_mod_cast h

end Budget18

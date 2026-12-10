import Submission.Common

/-! Splitting failed dart tests and counting the total number of dart/order pairs. -/
namespace ES548

open ES548IntervalReflection

variable {V : Type*} [Fintype V]

private lemma states_swap (a b : V) : states a b = states b a := by
  classical
  unfold states rest
  rw [Finset.erase_right_comm (a := a) (b := b)]

/-- A failed joined test can be charged to a left failure or, after reversing the
orientation of the dart, to a right failure. -/
theorem bad_split (G : SimpleGraph V) (P : V → V → List V → Prop) (L M : V → List V → Prop)
    (join : ∀ {a b : V}, G.Adj a b → ∀ {p s o : List V}, (p ++ s, o) ∈ states a b →
      L a p → M b s → P a b (p ++ s)) :
    bad G P ≤ bad G (fun a _ i => L a i) + bad G (fun a _ i => M a i) := by
  classical
  unfold bad
  -- Align the charge at the head with the corresponding tail in the second sum.
  conv_rhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  by_cases hab : G.Adj a b
  · simp only [if_pos hab, if_pos hab.symm, badAt]
    rw [states_swap b a]
    calc
      _ ≤ ((states a b).filter fun z => ¬∃ p s, p ++ s = z.1 ∧ L a p ∧ M b s).card := by
        apply Finset.card_le_card
        rintro ⟨i, o⟩ hz
        obtain ⟨hstate, hbad⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨hstate, ?_⟩
        rintro ⟨p, s, he, hp, hs⟩
        change p ++ s = i at he
        subst i
        exact hbad (join hab hstate hp hs)
      _ ≤ _ := by convert wordSplit (rest a b) (L a) (M b) using 1 <;> congr 4
  · have hba : ¬ G.Adj b a := fun h => hab h.symm
    simp [hab, hba]

/-- A split word is a permutation together with a cut position from zero to its length. -/
private lemma card_wordStates {α : Type*} [DecidableEq α] (U : List α) (hu : U.Nodup) :
    (wordStates U).card = (U.length + 1).factorial := by
  calc
    _ = (U.permutations.toFinset ×ˢ Finset.range (U.length + 1)).card := by
      refine Finset.card_bij' (fun z _ => (z.1 ++ z.2, z.1.length))
        (fun w _ => (w.1.take w.2, w.1.drop w.2)) ?_ ?_ ?_ ?_
      · rintro ⟨i, o⟩ h
        have hp := mem_wordStates.mp h
        simp only [Finset.mem_product, List.mem_toFinset, List.mem_permutations, Finset.mem_range]
        refine ⟨hp, ?_⟩
        rw [← hp.length_eq, List.length_append]; omega
      · rintro ⟨w, j⟩ h
        simp only [Finset.mem_product, List.mem_toFinset, List.mem_permutations] at h
        simpa only [mem_wordStates, List.take_append_drop] using h.1
      · rintro ⟨i, o⟩ _; simp
      · rintro ⟨w, j⟩ h
        simp only [Finset.mem_product, List.mem_toFinset, List.mem_permutations,
          Finset.mem_range] at h
        have hj : j ≤ w.length := by rw [h.1.length_eq]; exact Nat.lt_succ_iff.mp h.2
        simp [Nat.min_eq_left hj]
    _ = _ := by rw [Finset.card_product, Finset.card_range,
        List.toFinset_card_of_nodup (List.nodup_permutations _ hu), List.length_permutations,
        Nat.factorial_succ, Nat.mul_comm]

private lemma card_states_of_ne {a b : V} (h : a ≠ b) :
    (states a b).card = (Fintype.card V - 1).factorial := by
  classical
  unfold states rest
  rw [card_wordStates _ (Finset.nodup_toList _), Finset.length_toList,
    Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

/-- If every test fails, each dart contributes the full number of orders. -/
theorem bad_none (G : SimpleGraph V) (P : V → V → List V → Prop) (hn : ∀ a b i, ¬ P a b i) :
    bad G P = (2 * G.edgeSet.ncard) * (Fintype.card V - 1).factorial := by
  classical
  unfold bad
  calc
    _ = (∑ a : V, G.degree a) * (Fintype.card V - 1).factorial := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter, ← G.card_neighborFinset_eq_degree]
      apply Finset.sum_const_nat
      intro b hb
      simpa [badAt, hn] using card_states_of_ne ((G.mem_neighborFinset a b).mp hb).ne
    _ = _ := by rw [G.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']; rfl

/-- If every test succeeds, there are no failures to sum. -/
theorem bad_all (G : SimpleGraph V) (P : V → V → List V → Prop) (hy : ∀ a b i, P a b i) :
    bad G P = 0 := by
  classical
  simp [bad, badAt, hy]

end ES548

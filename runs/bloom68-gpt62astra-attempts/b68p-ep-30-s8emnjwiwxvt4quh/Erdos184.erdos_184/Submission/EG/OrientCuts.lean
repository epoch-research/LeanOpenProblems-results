import Submission.EG.OrientPairs

/-! # The separating level and the ordered pairs at that level -/

namespace EG184
open SimpleGraph Finset
variable {V : Type*}

private theorem cell_succ_div (x : V → ℕ) (i : ℕ) (v : V) :
    cell x (i+1) v = cell x i v / 2 := by simp [cell, Nat.div_div_eq_div_mul, pow_succ]

private theorem cell_eq_of_le {x : V → ℕ} {i j : ℕ} {v w : V}
    (he : cell x i v = cell x i w) (hij : i ≤ j) : cell x j v = cell x j w := by
  induction j, hij using Nat.le_induction with
  | base => exact he
  | succ j _ ih => simp only [cell_succ_div, ih]

/-- Distinct grid positions have a unique transition from distinct cells to a
common parent cell. The transition is strictly below the root level. -/
theorem existsUnique_across (K : ℕ) (x : V → ℕ) (hx : Function.Injective x)
    (hbound : ∀ v, x v < 2^K) {v w : V} (hne : v ≠ w) :
    ∃! l : ℕ, l < K ∧ Across x l v w := by
  classical
  have hroot : cell x K v = cell x K w := by simp [cell, Nat.div_eq_of_lt (hbound _)]
  have ex : ∃ n, cell x n v = cell x n w := ⟨K,hroot⟩
  have he := Nat.find_spec ex
  have hle := Nat.find_min' ex hroot
  cases h : Nat.find ex with
  | zero => rw [h] at he; exact False.elim (hne (hx (by simpa [cell] using he)))
  | succ n =>
    have hne' : cell x n v ≠ cell x n w := Nat.find_min ex (by omega)
    have ha : Across x n v w := ⟨h ▸ he,hne'⟩
    refine ⟨n, ⟨by omega,ha⟩, ?_⟩
    rintro m ⟨_,hm⟩
    rcases lt_trichotomy m n with hmn | hmn | hnm
    · exact (ha.2 (cell_eq_of_le hm.1 hmn)).elim
    · exact hmn
    · exact (hm.2 (cell_eq_of_le ha.1 hnm)).elim

namespace Orient
variable [Fintype V]

theorem group_mem (G : SimpleGraph V) (x : V → ℕ) (l : ℕ) (u w : V) :
    w ∈ group G x l u ↔ G.Adj u w ∧ Across x l u w := by simp [group]

open Classical in
/-- With multiplicities, the cut groups partition the neighbors. -/
theorem sum_groups (G : SimpleGraph V) (K : ℕ) (x : V → ℕ) (hx : Function.Injective x)
    (hbound : ∀ v, x v < 2^K) (v : V) :
    (∑ l ∈ range K, (group G x l v).val) = (G.neighborFinset v).val := by
  classical
  ext w
  rw [Multiset.count_sum']
  by_cases ha : G.Adj v w
  · obtain ⟨l,⟨hl,hac⟩,hu⟩ := existsUnique_across K x hx hbound ha.ne
    rw [sum_eq_single_of_mem l (mem_range.mpr hl)]
    · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) ((group_mem ..).mpr ⟨ha,hac⟩),
        Multiset.count_eq_one_of_mem (Finset.nodup _) ((G.mem_neighborFinset ..).mpr ha)]
    · intro i hi hne
      apply Multiset.count_eq_zero_of_notMem
      intro hmem
      exact hne (hu i ⟨mem_range.mp hi,((group_mem ..).mp hmem).2⟩)
  · rw [Multiset.count_eq_zero_of_notMem (fun h => ha ((G.mem_neighborFinset ..).mp h))]
    exact sum_eq_zero fun l _ => Multiset.count_eq_zero_of_notMem fun h => ha ((group_mem ..).mp h).1

/-- The pairs at one cut, plus the supplied loose incidence, account for the
whole group. In the original order the paired slots form a strictly sorted list. -/
theorem cut_pairs (G : SimpleGraph V) (x : V → ℕ) (hx : Function.Injective x)
    (l : ℕ) (s : V → Option V) (hs : GoodLoose G x l s) (v : V) :
    ∃ P : List (V × V), (slots P).Pairwise (fun a b => x a < x b) ∧
      (∀ w, w ∈ slots P ↔ w ∈ group G x l v ∧ s v ≠ some w) ∧
      (slots P : Multiset V) + ((s v).toList : Multiset V) = (group G x l v).val := by
  classical
  let _ : LinearOrder V := LinearOrder.lift' x hx
  let S := group G x l v
  suffices H : ∃ T : Finset V, Even T.card ∧ (∀ w, w ∈ T ↔ w ∈ S ∧ s v ≠ some w) ∧
      T.val + ((s v).toList : Multiset V) = S.val by
    obtain ⟨T,he,hm,hall⟩ := H
    have hslot := slots_pairs_even T.sort (by simpa using he)
    refine ⟨pairs T.sort, ?_, ?_, ?_⟩
    · rw [hslot]; exact T.sortedLT_sort.pairwise
    · simpa only [hslot, mem_sort] using hm
    · simpa only [hslot, sort_eq] using hall
  have hpar := hs.2 v
  cases h : s v with
  | none =>
    have hn : ¬ Odd S.card := of_decide_eq_false (p := oddGroup G x l v)
      (by simpa only [h, Option.isSome_none] using hpar.symm)
    refine ⟨S, Nat.not_odd_iff_even.mp hn, ?_, ?_⟩ <;> simp
  | some w =>
    have hw : w ∈ S := hs.1 v w h
    have ho : Odd S.card := of_decide_eq_true (p := oddGroup G x l v)
      (by simpa only [h, Option.isSome_some] using hpar.symm)
    have hc := card_erase_add_one hw
    refine ⟨S.erase w, Nat.even_iff.mpr (by rw [Nat.odd_iff] at ho; omega), ?_, ?_⟩
    · intro a; simp [and_comm, ne_comm]
    · rw [Option.toList_some, Multiset.coe_singleton, erase_val, add_comm, Multiset.singleton_add]
      exact Multiset.cons_erase hw

end Orient
end EG184

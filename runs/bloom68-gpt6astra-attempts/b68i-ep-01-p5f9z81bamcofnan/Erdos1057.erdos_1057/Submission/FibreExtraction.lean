import Submission.UpperBounds

/-!
# Finite concentration in a Carmichael-function fibre

On the grid `X = A * B²`, the large-lambda estimate leaves a contribution supported
on the `B³` positive lambda values up to `B³`. Choosing a largest fibre gives a
finite concentration bound. This does not resolve the original conjecture.
-/

open scoped BigOperators

namespace Erdos1057.Auxiliary

/-- A nonempty finite family has a member whose cardinality, multiplied by the
number of indices, bounds the cardinality of the union. -/
theorem exists_ncard_biUnion_le_card_mul {ι α : Type*}
    (t : Finset ι) (s : ι → Set α) (ht : t.Nonempty) :
    ∃ i ∈ t, (⋃ j ∈ t, s j).ncard ≤ t.card * (s i).ncard := by
  classical
  obtain ⟨i, hi, hmax⟩ := t.exists_max_image (fun j ↦ (s j).ncard) ht
  refine ⟨i, hi, (t.set_ncard_biUnion_le s).trans ?_⟩
  calc
    ∑ j ∈ t, (s j).ncard ≤ ∑ _j ∈ t, (s i).ncard := Finset.sum_le_sum hmax
    _ = t.card * (s i).ncard := by simp

/-- Some positive lambda value at most `B³` captures the total Carmichael count
up to `A * B²`, apart from the large-lambda error `4 * A * B` and the factor `B³`.
The chosen fibre is allowed to be empty. -/
theorem exists_lambda_fibre_count_grid_le (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ B ^ 3 ∧
      (Set.ncard {n : ℕ | IsCarmichael n ∧ n ≤ A * B ^ 2} : ℝ) ≤
        4 * (A : ℝ) * B + (B : ℝ) ^ 3 *
          (Set.ncard {n : ℕ | IsCarmichael n ∧ n ≤ A * B ^ 2 ∧
            ArithmeticFunction.carmichael n = m} : ℝ) := by
  classical
  let F : ℕ → Set ℕ := fun m ↦ {n | IsCarmichael n ∧ n ≤ A * B ^ 2 ∧
    ArithmeticFunction.carmichael n = m}
  let L : Set ℕ := {n | IsCarmichael n ∧ n ≤ A * B ^ 2 ∧
    B ^ 3 < ArithmeticFunction.carmichael n}
  let I := Finset.Icc 1 (B ^ 3)
  have hI : I.Nonempty := Finset.nonempty_Icc.mpr (pow_pos hB 3)
  obtain ⟨m, hm, hfibre⟩ := exists_ncard_biUnion_le_card_mul I F hI
  refine ⟨m, (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2, ?_⟩
  have hpartition : {n : ℕ | IsCarmichael n ∧ n ≤ A * B ^ 2} =
      L ∪ ⋃ k ∈ I, F k := by
    ext n
    constructor
    · rintro ⟨hn, hbound⟩
      by_cases hlarge : B ^ 3 < ArithmeticFunction.carmichael n
      · exact Or.inl ⟨hn, hbound, hlarge⟩
      · apply Or.inr
        have hn' := isCarmichael_iff_lambda_dvd.mp hn
        have hpos : 0 < ArithmeticFunction.carmichael n :=
          Nat.pos_of_dvd_of_pos hn'.2.2 (Nat.sub_pos_of_lt hn'.1)
        apply Set.mem_iUnion.mpr
        refine ⟨ArithmeticFunction.carmichael n, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_Icc.mpr ⟨hpos, le_of_not_gt hlarge⟩
        · exact ⟨hn, hbound, rfl⟩
    · rintro (hn | hn)
      · exact ⟨hn.1, hn.2.1⟩
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hn
        obtain ⟨_, hk⟩ := Set.mem_iUnion.mp hk
        exact ⟨hk.1, hk.2.1⟩
  have hcount : Set.ncard {n : ℕ | IsCarmichael n ∧ n ≤ A * B ^ 2} ≤
      L.ncard + B ^ 3 * (F m).ncard := by
    rw [hpartition]
    calc
      (L ∪ ⋃ k ∈ I, F k).ncard ≤ L.ncard + (⋃ k ∈ I, F k).ncard :=
        Set.ncard_union_le _ _
      _ ≤ L.ncard + B ^ 3 * (F m).ncard := by
        apply Nat.add_le_add_left
        simpa only [I, Nat.card_Icc, Nat.add_sub_cancel] using hfibre
  calc
    _ ≤ (L.ncard : ℝ) + (B : ℝ) ^ 3 * ((F m).ncard : ℝ) := by
      exact_mod_cast hcount
    _ ≤ 4 * (A : ℝ) * B + (B : ℝ) ^ 3 * ((F m).ncard : ℝ) :=
      add_le_add (large_lambda_count_grid_le A B hA hB) le_rfl

end Erdos1057.Auxiliary

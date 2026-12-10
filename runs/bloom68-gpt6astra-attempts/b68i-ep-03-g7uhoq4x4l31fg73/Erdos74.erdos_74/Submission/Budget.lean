import Submission.Bounds

/-!
# A diverging budget below the quantitative thresholds

The budget is one more than the least index `i` for which `threshold (i + 2)`
covers the input. Its divergence only uses bounds on finite collections of
thresholds, not monotonicity of `threshold`.
-/

namespace Erdos74Counterexample

private theorem exists_threshold_index (n : ℕ) : ∃ i : ℕ, n ≤ threshold (i + 2) :=
  ⟨n, (Nat.le_add_right n 2).trans (le_threshold (n + 2))⟩

/-- An unbounded budget that stays below every threshold parameter covering its input. -/
noncomputable def budget (n : ℕ) : ℕ :=
  Nat.find (exists_threshold_index n) + 1

/-- A threshold with parameter at least two forces the budget below that parameter. -/
theorem budget_lt {n t : ℕ} (ht : 2 ≤ t) (hn : n ≤ threshold t) : budget n < t := by
  have hi : Nat.find (exists_threshold_index n) ≤ t - 2 :=
    Nat.find_min' (exists_threshold_index n) (by
      simpa only [Nat.sub_add_cancel ht] using hn)
  unfold budget
  omega

/-- The budget tends to infinity, even without monotonicity of the thresholds. -/
theorem budget_tendsto : Filter.Tendsto budget Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.2 ?_
  intro b
  refine ⟨(Finset.range (b + 1)).sum (fun i => threshold (i + 2)) + 1, ?_⟩
  intro n hn
  have hspec := Nat.find_spec (exists_threshold_index n)
  change b ≤ Nat.find (exists_threshold_index n) + 1
  by_contra h
  have hi : Nat.find (exists_threshold_index n) ∈ Finset.range (b + 1) := by
    apply Finset.mem_range.mpr
    omega
  have hle : threshold (Nat.find (exists_threshold_index n) + 2) ≤
      (Finset.range (b + 1)).sum (fun i => threshold (i + 2)) :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (threshold (i + 2))) hi
  omega

end Erdos74Counterexample

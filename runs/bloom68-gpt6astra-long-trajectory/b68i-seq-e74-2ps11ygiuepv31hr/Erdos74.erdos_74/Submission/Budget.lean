import Submission.Bounds

/-!
# Diagonal budgets

For any sequence of finite bounds, construct a budget tending to infinity that is
strictly less than each positive level throughout the corresponding bounded interval.
No monotonicity or growth hypothesis on the given bounds is needed.
-/

namespace E74

open Filter
open scoped BigOperators

/-- An increasing, unbounded majorant of an arbitrary sequence of bounds. -/
private def budgetMajorant (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  k + ∑ i ∈ Finset.range (k + 1), a i

private theorem budgetMajorant_mono (a : ℕ → ℕ) : Monotone (budgetMajorant a) := by
  intro i j hij
  exact Nat.add_le_add hij
    (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hij 1)))

private theorem le_budgetMajorant (a : ℕ → ℕ) (k : ℕ) :
    a k ≤ budgetMajorant a k := by
  have h : a k ≤ ∑ i ∈ Finset.range (k + 1), a i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (a i))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  exact h.trans (Nat.le_add_left _ _)

private theorem budgetMajorant_exists (a : ℕ → ℕ) (n : ℕ) :
    ∃ j, n ≤ budgetMajorant a (j + 1) := by
  refine ⟨n, ?_⟩
  exact (Nat.le_succ n).trans (Nat.le_add_right _ _)

/-- The least level whose next majorant reaches the input size. -/
noncomputable def slowBudget (a : ℕ → ℕ) : ℕ → ℕ :=
  fun n => Nat.find (budgetMajorant_exists a n)

/-- The diagonal budget tends to infinity for every sequence of finite bounds. -/
theorem slowBudget_tendsto (a : ℕ → ℕ) : Tendsto (slowBudget a) atTop atTop := by
  refine tendsto_atTop_atTop.mpr ?_
  intro k
  refine ⟨budgetMajorant a k + 1, ?_⟩
  intro n hn
  by_contra h
  have hk : slowBudget a n + 1 ≤ k := by omega
  have hspec : n ≤ budgetMajorant a (slowBudget a n + 1) :=
    Nat.find_spec (budgetMajorant_exists a n)
  have hle : n ≤ budgetMajorant a k :=
    hspec.trans (budgetMajorant_mono a hk)
  omega

/-- Below the bound at a positive level, the budget is strictly below that level. -/
theorem slowBudget_lt (a : ℕ → ℕ) {k n : ℕ} (hk : 0 < k) (hn : n ≤ a k) :
    slowBudget a n < k := by
  have hw : n ≤ budgetMajorant a (k - 1 + 1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact hn.trans (le_budgetMajorant a k)
  have hf : slowBudget a n ≤ k - 1 :=
    Nat.find_min' (budgetMajorant_exists a n) hw
  omega

/-- The diagonal budget for the finite obstruction bounds. -/
noncomputable def counterBudget : ℕ → ℕ := slowBudget obstructionBound

/-- The obstruction budget tends to infinity. -/
theorem counterBudget_tendsto : Tendsto counterBudget atTop atTop :=
  slowBudget_tendsto obstructionBound

/-- An obstruction at positive level `k` has budget strictly less than `k`. -/
theorem counterBudget_lt {k n : ℕ} (hk : 0 < k) (hn : n ≤ obstructionBound k) :
    counterBudget n < k :=
  slowBudget_lt obstructionBound hk hn

end E74

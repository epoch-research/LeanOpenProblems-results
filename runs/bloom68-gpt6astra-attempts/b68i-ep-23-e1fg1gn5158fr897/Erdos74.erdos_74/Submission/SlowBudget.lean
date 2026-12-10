import FormalConjecturesUtil

/-! A generic slowly growing budget, independent of any graph construction. -/

namespace Erdos74Proof

/-- Any sequence of finite bounds admits a budget tending to infinity that is
strictly below `t` on all inputs bounded by `B t`, for every positive `t`.
No monotonicity or unboundedness of `B` is required. -/
theorem exists_slow_budget (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Filter.Tendsto f Filter.atTop Filter.atTop ∧
      ∀ t : ℕ, 0 < t → ∀ n : ℕ, n ≤ B t → f n < t := by
  let C : ℕ → ℕ := fun k => k + ∑ i ∈ Finset.range (k + 1), B (i + 1)
  have hC : Monotone C := by
    intro a b hab
    exact Nat.add_le_add hab
      (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hab 1)))
  have hex (n : ℕ) : ∃ k : ℕ, n ≤ C k :=
    ⟨n, Nat.le_add_right n _⟩
  refine ⟨fun n => Nat.find (hex n), ?_, ?_⟩
  · apply Filter.tendsto_atTop_atTop.mpr
    intro k
    refine ⟨C k + 1, ?_⟩
    intro n hn
    have hspec := Nat.find_spec (hex n)
    by_contra h
    have hle : Nat.find (hex n) ≤ k := by omega
    have hbound := hC hle
    omega
  · intro t ht n hn
    have hBt : B t ≤ C (t - 1) := by
      dsimp only [C]
      rw [Finset.sum_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ t)]
      omega
    exact lt_of_le_of_lt (Nat.find_min' (hex n) (hn.trans hBt)) (by omega)

end Erdos74Proof

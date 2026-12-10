import FormalConjecturesUtil

/-!
# A slowly growing function for arbitrary budgets

Finite avoidance yields an unbounded function satisfying every prescribed
finite initial-segment constraint, without any monotonicity assumption.
-/

namespace E74

/-- Every sequence of finite budgets admits a function tending to infinity
that stays below half of each applicable positive budget. -/
theorem exists_slow_function (N : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Filter.Tendsto f Filter.atTop Filter.atTop ∧
      ∀ n k : ℕ, 0 < k → n ≤ N k → 2 * f n < k := by
  classical
  let S (n : ℕ) : Set ℕ := {k | 0 < k ∧ n ≤ N k} ∪ {2 * n + 1}
  let g (n : ℕ) : ℕ := sInf (S n)
  have hg_mem (n : ℕ) : g n ∈ S n :=
    Nat.sInf_mem ⟨2 * n + 1, Or.inr rfl⟩
  have hg_pos (n : ℕ) : 0 < g n := by
    rcases hg_mem n with h | h
    · exact h.1
    · have : g n = 2 * n + 1 := h
      omega
  refine ⟨fun n => (g n - 1) / 2, ?_, ?_⟩
  · apply Filter.tendsto_atTop_atTop.mpr
    intro m
    refine ⟨1 + m + (Finset.range (2 * m + 1)).sum N, ?_⟩
    intro n hn
    have hlarge : 2 * m < g n := by
      by_contra h
      have hsmall : g n ∈ Finset.range (2 * m + 1) :=
        Finset.mem_range.mpr (by omega)
      have hN : N (g n) ≤ (Finset.range (2 * m + 1)).sum N :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (N i)) hsmall
      rcases hg_mem n with hmem | hmem
      · have := hmem.2
        omega
      · have : g n = 2 * n + 1 := hmem
        omega
    change m ≤ (g n - 1) / 2
    omega
  · intro n k hk hn
    have hle : g n ≤ k := Nat.sInf_le (s := S n) (Or.inl ⟨hk, hn⟩)
    have hpos := hg_pos n
    change 2 * ((g n - 1) / 2) < k
    omega

end E74

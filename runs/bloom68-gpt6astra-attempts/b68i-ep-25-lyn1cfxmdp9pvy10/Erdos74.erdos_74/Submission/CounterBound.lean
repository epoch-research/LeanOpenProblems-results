import Submission.Basic

/-!
# A slowly diverging counterexample bound

The function is the largest `k` for which `2^(16*k^2) < n`, with value zero
when there is no such `k`. Its elementary inverse-threshold properties avoid
any use of real logarithms or asymptotic estimates.
-/

namespace Erdos74Proof

open Filter

/-- An integer-valued function of order `√(log n)` used to refute the conjecture. -/
def counterBound (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => 2 ^ (16 * k ^ 2) < n) n

theorem counterBound_tendsto : Tendsto counterBound atTop atTop := by
  refine tendsto_atTop_atTop.mpr ?_
  intro k
  refine ⟨max k (2 ^ (16 * k ^ 2) + 1), ?_⟩
  intro n hn
  apply Nat.le_findGreatest
  · exact (le_max_left _ _).trans hn
  · exact lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hn)

/-- At each threshold, the allowed number of deletions is strictly smaller
than the index of that threshold. -/
theorem counterBound_lt (n k : ℕ) (hk : 0 < k) (hn : n ≤ 2 ^ (16 * k ^ 2)) :
    counterBound n < k := by
  by_contra h
  have hle : k ≤ counterBound n := by omega
  have hpos : counterBound n ≠ 0 := by omega
  have hs : 2 ^ (16 * (counterBound n) ^ 2) < n :=
    Nat.findGreatest_of_ne_zero (P := fun j => 2 ^ (16 * j ^ 2) < n) rfl hpos
  have hp : 2 ^ (16 * k ^ 2) ≤ 2 ^ (16 * (counterBound n) ^ 2) := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hle 2)
  omega

end Erdos74Proof

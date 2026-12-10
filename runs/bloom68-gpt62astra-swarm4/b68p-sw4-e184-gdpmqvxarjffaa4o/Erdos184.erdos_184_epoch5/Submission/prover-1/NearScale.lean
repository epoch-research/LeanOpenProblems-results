import FormalConjecturesUtil

/-! # Natural-number scales for the high minimum-degree bound -/

namespace Erdos184.Highmin

open Finset in
/-- If `2 ^ n ≤ k`, the lower terms of the binomial expansion of `(k + 1) ^ n`
sum to at most its leading term. -/
private theorem succ_pow_le_twice {k n : ℕ} (hk : 2 ^ n ≤ k) :
    (k + 1) ^ n ≤ 2 * k ^ n := by
  obtain _ | n := n
  · simp
  have hkpos : 0 < k := (Nat.pow_pos (by decide : 0 < 2)).trans_le hk
  have hcoeff : (∑ i ∈ range (n + 1), (n + 1).choose i) ≤ 2 ^ (n + 1) := by
    rw [← Nat.sum_range_choose (n + 1)]
    exact sum_le_sum_of_subset (range_mono (Nat.le_succ _))
  have hlow : (∑ i ∈ range (n + 1), k ^ i * (n + 1).choose i) ≤ k ^ (n + 1) := calc
    _ ≤ ∑ i ∈ range (n + 1), k ^ n * (n + 1).choose i :=
      sum_le_sum fun i hi ↦ Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hkpos (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ = k ^ n * (∑ i ∈ range (n + 1), (n + 1).choose i) := (mul_sum _ _ _).symm
    _ ≤ k ^ (n + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ (hcoeff.trans hk)
  rw [add_pow, sum_range_succ _ (n + 1)]
  simpa [two_mul] using Nat.add_le_add_right hlow (k ^ (n + 1))

/-- Every sufficiently large `N` is between a thousandth power and twice that power. -/
theorem exists_scale (K : ℕ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ k : ℕ, K ≤ k ∧ k ^ 1000 ≤ N ∧ N ≤ 2 * k ^ 1000 := by
  have hn : (1000 : ℕ) ≠ 0 := by decide
  refine ⟨max K (2 ^ 1000) ^ 1000, ?_⟩
  intro N hN
  have hk : max K (2 ^ 1000) ≤ Nat.nthRoot 1000 N := (Nat.le_nthRoot_iff hn).2 hN
  refine ⟨Nat.nthRoot 1000 N, (le_max_left _ _).trans hk, Nat.pow_nthRoot_le (.inl hn), ?_⟩
  exact (Nat.lt_pow_nthRoot_add_one hn N).le.trans
    (succ_pow_le_twice (n := 1000) ((le_max_right _ _).trans hk))

/-- Transport the minimum-degree inequality to the chosen scale. -/
lemma scale_min_degree {k N d : ℕ} (hk : k ^ 1000 ≤ N) (hd : N ^ 999 ≤ d ^ 1000) :
    k ^ 999 ≤ d := by
  apply (Nat.pow_left_strictMono (by decide : (1000 : ℕ) ≠ 0)).le_iff_le.1
  rw [pow_right_comm k 999 1000]
  exact (pow_le_pow_left' hk 999).trans hd

end Erdos184.Highmin

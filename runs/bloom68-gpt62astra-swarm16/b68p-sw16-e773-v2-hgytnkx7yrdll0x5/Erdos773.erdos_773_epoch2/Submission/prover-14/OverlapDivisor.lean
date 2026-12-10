import Mathlib

/-! A uniform, elementary subpower bound on the divisor function. No analytic
number theory or estimates for the distribution of primes are used. -/
namespace Erdos773.Overlap
open Finset

/-- A small prime costs at most one factor of `k^k`, regardless of its valuation.
Write `v=k*q+r`; then `v+1 ≤ k*(q+1) ≤ k*2^q`. -/
private theorem small_prime_cost (v k : ℕ) (hk : 0 < k) : (v+1)^k ≤ k^k * 2^v := by
  have h : v+1 ≤ k*(v/k+1) := by
    rw [Nat.mul_add_one]; have := Nat.div_add_mod v k; have := Nat.mod_lt v hk; omega
  calc
    _ ≤ (k * 2^(v/k))^k := Nat.pow_le_pow_left
      (h.trans (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := v/k)))) _
    _ = k^k * 2^(v/k*k) := by rw [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..))

/-- Uniform for *every* positive integer. The constant is independent of `n`.
Only primes below `2^k` cost a factor beyond `p^v`. -/
theorem divisor_pow_le (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    n.divisors.card^k ≤ (k^k)^(2^k) * n := by
  classical
  let cost (p : ℕ) := if p < 2^k then k^k else 1
  have loc (p v : ℕ) (hp : 2 ≤ p) : (v+1)^k ≤ cost p * p^v := by
    by_cases h : p < 2^k
    · simpa only [cost, if_pos h] using (small_prime_cost v k hk).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp v))
    · simp only [cost, if_neg h, one_mul]
      calc
        _ ≤ (2^v)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ = (2^k)^v := by rw [← pow_mul, Nat.mul_comm v k, pow_mul]
        _ ≤ p^v := Nat.pow_le_pow_left (le_of_not_gt h) v
  have hcard : (n.primeFactors.filter (· < 2^k)).card ≤ 2^k := by
    apply le_trans _ (card_range (2^k)).le
    apply card_le_card
    intro p hp; exact mem_range.mpr (mem_filter.mp hp).2
  have hcost : ∏ p ∈ n.primeFactors, cost p ≤ (k^k)^(2^k) := by
    simp only [cost, prod_ite, prod_const, one_pow, mul_one]
    exact Nat.pow_le_pow_right (pow_pos hk _) hcard
  calc
    _ = ∏ p ∈ n.primeFactors, (n.factorization p+1)^k := by rw [Nat.card_divisors hn.ne', prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (cost p * p^(n.factorization p)) := by
      exact prod_le_prod' (fun p hp => loc _ _ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = (∏ p ∈ n.primeFactors, cost p) * n := by rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne']
    _ ≤ _ := Nat.mul_le_mul_right _ hcost

end Erdos773.Overlap

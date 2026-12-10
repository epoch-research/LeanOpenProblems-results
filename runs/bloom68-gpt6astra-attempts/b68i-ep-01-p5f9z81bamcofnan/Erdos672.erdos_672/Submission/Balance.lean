import Submission.FactorialBudget

/-!
# Equal-product partitions of primitive progressions

If each term divides the product of the remaining terms, then every term
already divides `(k - 1)!`. In particular this holds when a partition of the
indices has equal products. This is a restriction on a construction method,
not a statement about all perfect-power products.
-/

namespace Erdos672Balance

open Erdos672Valuations Erdos672FactorialBudget

/-- Covering every term by the other terms bounds every prime valuation by
its factorial budget. -/
theorem term_dvd_factorial_of_dvd_off_product {n d k : ℕ}
    (hn : 0 < n) (hnd : n.gcd d = 1)
    (hcover : ∀ h < k, n + h * d ∣
      ∏ j ∈ (Finset.range k).erase h, (n + j * d))
    {i : ℕ} (hi : i < k) : n + i * d ∣ (k - 1).factorial := by
  apply (Nat.factorization_prime_le_iff_dvd
    (ne_of_gt (term_pos hn i)) (Nat.factorial_ne_zero _)).mp
  intro p hp
  by_cases hpd : p ∣ d
  · rw [factorization_eq_zero_of_prime_dvd_difference hnd hp hpd i]
    exact Nat.zero_le _
  · obtain ⟨h, hh, hmax⟩ := exists_maximal_anchor n d p (by omega : 0 < k)
    have hle := (Nat.factorization_le_iff_dvd
      (ne_of_gt (term_pos hn h))
      (ne_of_gt (Finset.prod_pos (fun j _ => term_pos hn j)))).mpr (hcover h hh) p
    rw [Nat.factorization_prod_apply (fun j _ => ne_of_gt (term_pos hn j))] at hle
    exact (hmax i hi).trans (hle.trans (maximal_anchor_off_sum_le hn hp hpd hh hmax))

/-- An equal-product partition supplies the divisibility used above. -/
theorem term_dvd_off_product_of_balance {n d k : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range k)
    (heq : (∏ i ∈ S, (n + i * d)) =
      ∏ i ∈ Finset.range k \ S, (n + i * d))
    {h : ℕ} (hh : h < k) :
    n + h * d ∣ ∏ i ∈ (Finset.range k).erase h, (n + i * d) := by
  by_cases hhS : h ∈ S
  · have hdiv : n + h * d ∣ ∏ i ∈ Finset.range k \ S, (n + i * d) := by
      rw [← heq]
      exact Finset.dvd_prod_of_mem _ hhS
    apply hdiv.trans (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
    intro j hj
    obtain ⟨hjk, hjS⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hjS hhS, hjk⟩
  · have hdiv : n + h * d ∣ ∏ i ∈ S, (n + i * d) := by
      rw [heq]
      exact Finset.dvd_prod_of_mem _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hh, hhS⟩)
    apply hdiv.trans (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
    intro j hj
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hhS hj, hS hj⟩

/-- Equal-product partitions force every individual term to divide the
factorial, uniformly in the length and the chosen partition. -/
theorem term_dvd_factorial_of_balance {n d k : ℕ} {S : Finset ℕ}
    (hn : 0 < n) (hnd : n.gcd d = 1) (hS : S ⊆ Finset.range k)
    (heq : (∏ i ∈ S, (n + i * d)) =
      ∏ i ∈ Finset.range k \ S, (n + i * d))
    {i : ℕ} (hi : i < k) : n + i * d ∣ (k - 1).factorial := by
  exact term_dvd_factorial_of_dvd_off_product hn hnd
    (fun _ hh => term_dvd_off_product_of_balance hS heq hh) hi

/-- Consequently the largest term is at most `(k - 1)!`. -/
theorem largest_term_le_factorial_of_balance {n d k : ℕ} {S : Finset ℕ}
    (hn : 0 < n) (hnd : n.gcd d = 1) (hk : 0 < k)
    (hS : S ⊆ Finset.range k)
    (heq : (∏ i ∈ S, (n + i * d)) =
      ∏ i ∈ Finset.range k \ S, (n + i * d)) :
    n + (k - 1) * d ≤ (k - 1).factorial := by
  exact Nat.le_of_dvd (Nat.factorial_pos _)
    (term_dvd_factorial_of_balance hn hnd hS heq (by omega : k - 1 < k))

end Erdos672Balance

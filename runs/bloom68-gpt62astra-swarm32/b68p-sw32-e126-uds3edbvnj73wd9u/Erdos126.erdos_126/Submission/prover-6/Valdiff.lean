import FormalConjecturesUtil

/-! # The pairwise valuation inequality for the signed residue kernel -/

namespace Erdos126

theorem valdiff_sum_eq_log {S : Finset ℕ} {m : ℕ} (hm : m.primeFactors ⊆ S) :
    (∑ p ∈ S, (m.factorization p : ℝ) * Real.log p) = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization]
  symm
  exact Finsupp.sum_of_support_subset _ hm _ (by simp)

theorem valdiff_sum_le_log {S : Finset ℕ} {m : ℕ} :
    (∑ p ∈ S, (m.factorization p : ℝ) * Real.log p) ≤ Real.log m := by
  rw [← valdiff_sum_eq_log (S := S ∪ m.primeFactors) Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (by intros; positivity)

theorem valdiff_le {S : Finset ℕ} {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c)
    (hsum : (b+c).primeFactors ⊆ S) : ∑ q ∈ S, (((Nat.dist b c).factorization q : ℝ)-
      ((b+c).factorization q : ℝ)) * Real.log q ≤ 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib, sub_nonpos]
  rw [valdiff_sum_eq_log hsum]
  refine valdiff_sum_le_log.trans (Real.log_le_log ?_ ?_)
  · exact_mod_cast Nat.dist_pos_of_ne hne
  · exact_mod_cast (show Nat.dist b c ≤ b + c by unfold Nat.dist; omega)

end Erdos126

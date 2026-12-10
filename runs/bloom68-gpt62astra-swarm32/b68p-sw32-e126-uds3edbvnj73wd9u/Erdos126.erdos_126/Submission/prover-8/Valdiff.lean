import FormalConjecturesUtil

/-! # Logarithmic prime weights of sums and differences -/

namespace Erdos126

/-- For numbers with prime support in `S`, the logarithm is a sum of their prime weights. -/
theorem sum_val_log_eq {n : ℕ} {S : Finset ℕ} (hs : n.primeFactors ⊆ S) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization]
  exact (Finsupp.sum_of_support_subset n.factorization hs (fun p t => (t : ℝ) * Real.log p)
    (by simp)).symm

/-- A partial sum of prime weights is at most the logarithm. -/
theorem sum_val_log_le (n : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  rw [← sum_val_log_eq (S := S ∪ n.primeFactors) Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))

/-- Every two distinct positive elements have negative total signed overlap on `S` if
`S` includes the prime factors of their sum. -/
theorem valdiff_lt {S : Finset ℕ} {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c)
    (hsum : (b+c).primeFactors ⊆ S) :
    ∑ q ∈ S, (((Nat.dist b c).factorization q : ℝ) - ((b+c).factorization q : ℝ)) * Real.log q < 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib, sum_val_log_eq hsum, sub_lt_zero]
  refine (sum_val_log_le _ _).trans_lt (Real.log_lt_log ?_ ?_)
  · exact_mod_cast Nat.dist_pos_of_ne hne
  · exact_mod_cast (show Nat.dist b c < b+c by unfold Nat.dist; omega)

/-- Non-strict form of `valdiff_lt` for bounding sums. -/
theorem valdiff_le {S : Finset ℕ} {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c)
    (hsum : (b+c).primeFactors ⊆ S) :
    ∑ q ∈ S, (((Nat.dist b c).factorization q : ℝ) - ((b+c).factorization q : ℝ)) * Real.log q ≤ 0 :=
  (valdiff_lt hb hc hne hsum).le

end Erdos126

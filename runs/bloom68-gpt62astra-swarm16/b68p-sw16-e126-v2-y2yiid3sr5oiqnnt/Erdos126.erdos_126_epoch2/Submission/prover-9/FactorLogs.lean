import Submission.PolyBase
/-! The prime support of off-diagonal sums allows their exact logarithmic expansion. -/
namespace Erdos126.Poly
lemma wt_nonneg (p n : ℕ) : 0 ≤ wt p n := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
lemma sum_wt_eq (S : Finset ℕ) (n : ℕ) (_hn : 0<n) (h : n.primeFactors ⊆ S) : ∑ p ∈ S, wt p n = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization]
  change ∑ p ∈ S, wt p n = ∑ p ∈ n.primeFactors, wt p n
  apply (Finset.sum_subset h ?_).symm
  intro p hp hpn
  have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hpn
  simp [wt, hz]
lemma sum_wt_le (S : Finset ℕ) (n : ℕ) (hn : 0<n) : ∑ p ∈ S, wt p n ≤ Real.log n := by
  rw [← sum_wt_eq (S ∪ n.primeFactors) n hn Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ wt_nonneg _ _
end Erdos126.Poly

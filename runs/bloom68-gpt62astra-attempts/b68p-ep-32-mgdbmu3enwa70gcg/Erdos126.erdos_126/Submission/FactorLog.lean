import Submission.Base

/-! Logarithmic forms of the prime factorization of a positive natural number. -/

namespace Erdos126

/-- All nonzero summands occur at prime factors of `m`, so any set containing
those factors recovers the full logarithm. -/
theorem logFactors_eq (S : Finset ℕ) {m : ℕ} (hm : 0 < m) (hs : m.primeFactors ⊆ S) :
    ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p = Real.log m := by
  have hprod : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.ne'
  calc
    ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p =
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log p := by
      symm
      apply Finset.sum_subset hs
      intro p _ hp
      have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]
    _ = Real.log (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) := by
      rw [Real.log_prod]
      · simp only [Real.log_pow]
      · intro p hp
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ = Real.log m := congrArg Real.log hprod.symm

/-- Restricting the log factorization to any finite set can only decrease it. -/
theorem logFactors_le (S : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p ≤ Real.log m := by
  calc
    ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p ≤
        ∑ p ∈ S ∪ m.primeFactors, (m.factorization p : ℝ) * Real.log p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    _ = Real.log m := logFactors_eq _ hm Finset.subset_union_right

end Erdos126

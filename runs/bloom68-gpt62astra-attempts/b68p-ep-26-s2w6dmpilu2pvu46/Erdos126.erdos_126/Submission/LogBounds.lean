import Submission.Base

/-! # Prime support and logarithmic bounds for the reduced sum -/

namespace Erdos126

theorem prime_of_mem_sumPrimes {A : Finset ℕ} {p : ℕ} (hp : p ∈ sumPrimes A) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

/-- The reduced sum divides one factor of the off-diagonal product, and that product
is nonzero even when `0 ∈ A`: distinct naturals cannot both be zero. -/
theorem redPlus_primeFactors_subset_sumPrimes {A : Finset ℕ} {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    (redPlus x y).primeFactors ⊆ sumPrimes A := by
  unfold sumPrimes
  apply Nat.primeFactors_mono
  · exact (redPlus_dvd_add x y).trans (Finset.dvd_prod_of_mem
      (fun ab : ℕ × ℕ ↦ ab.1 + ab.2) (a := (x, y)) (Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩))
  · apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨a, b⟩ hab
    have hab' : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
    change a + b ≠ 0
    omega

/-- The factorization formula for `log n` is unchanged by extending the index set
past the support of the factorization. -/
private theorem log_eq_sum_of_primeFactors_subset {n : ℕ} {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) :
    Real.log n = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization n]
  exact n.factorization.sum_of_support_subset hS _ (by simp)

private theorem sum_factorization_mul_log_le (n : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  rw [log_eq_sum_of_primeFactors_subset (n := n) (S := S ∪ n.primeFactors) Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

/-- All positive contributions to the cost are included. The subtracted sum is at
most the full logarithm of the reduced difference. -/
theorem sum_cost_nonneg {x y : ℕ} {S : Finset ℕ} (hxy : x ≠ y)
    (hS : (redPlus x y).primeFactors ⊆ S) : 0 ≤ ∑ p ∈ S, cost p x y := by
  simp only [cost, sub_mul, Finset.sum_sub_distrib, sub_nonneg, ← log_eq_sum_of_primeFactors_subset hS]
  refine (sum_factorization_mul_log_le (redMinus x y) S).trans (Real.log_le_log ?_ ?_)
  · exact_mod_cast redMinus_pos hxy
  · exact_mod_cast redMinus_le_redPlus x y

theorem weight_nonneg (p x y : ℕ) : 0 ≤ weight p x y :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

private theorem sub_cast_le_cast_tsub (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (le_tsub_add : a ≤ a - b + b)

/-- Replacing subtraction of real exponents by truncated subtraction can only
increase the sum; the full logarithmic contribution of the subtracted exponents is `log 2`. -/
theorem log_redPlus_sub_log_two_le_sum_weight {x y : ℕ} {S : Finset ℕ}
    (hS : (redPlus x y).primeFactors ⊆ S) :
    Real.log (redPlus x y) - Real.log 2 ≤ ∑ p ∈ S, weight p x y := by
  calc
    Real.log (redPlus x y) - Real.log 2 ≤
        Real.log (redPlus x y) - ∑ p ∈ S, ((2 : ℕ).factorization p : ℝ) * Real.log p :=
      sub_le_sub_left (sum_factorization_mul_log_le 2 S) _
    _ = ∑ p ∈ S, (((redPlus x y).factorization p : ℝ) - ((2 : ℕ).factorization p : ℝ)) *
          Real.log p := by
      simp only [log_eq_sum_of_primeFactors_subset hS, sub_mul, Finset.sum_sub_distrib]
    _ ≤ _ := Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right
      (sub_cast_le_cast_tsub _ _) (Real.log_natCast_nonneg p)

end Erdos126

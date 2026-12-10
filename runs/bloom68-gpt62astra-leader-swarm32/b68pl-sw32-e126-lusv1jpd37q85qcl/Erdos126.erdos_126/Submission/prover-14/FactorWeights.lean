import FormalConjecturesUtil

open Finset

namespace Erdos126

theorem sum_factor_log_eq (S : Finset ℕ) (n : ℕ) (hS : n.primeFactors ⊆ S) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization]
  exact (Finsupp.sum_of_support_subset n.factorization (s := S)
    (by rwa [Nat.support_factorization]) (fun p t ↦ (t : ℝ) * Real.log p) (by simp)).symm

theorem sum_factor_log_le (S : Finset ℕ) (n : ℕ) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) ≤ Real.log n := by
  rw [← sum_factor_log_eq (n.primeFactors ∪ S) n subset_union_left]
  exact sum_le_sum_of_subset_of_nonneg subset_union_right fun p _ _ ↦
    mul_nonneg (by positivity) (Real.log_natCast_nonneg p)

theorem log_sub_log_two_le_corrected (S : Finset ℕ) (n : ℕ) (hS : n.primeFactors ⊆ S) :
    Real.log n - Real.log 2 ≤ ∑ p ∈ S,
      ((n.factorization p - (if p = 2 then 1 else 0) : ℕ) : ℝ) * Real.log p := by
  rw [← sum_factor_log_eq _ _ hS, sub_le_iff_le_add]
  calc
    _ ≤ ∑ p ∈ S, (((n.factorization p - (if p = 2 then 1 else 0) : ℕ) : ℝ) *
          Real.log p + (if p = 2 then Real.log 2 else 0)) := by
      apply sum_le_sum
      intro p hp
      by_cases h2 : p = 2
      · subst p
        norm_num only [Nat.cast_ofNat, if_true]
        have he : n.factorization 2 ≤ n.factorization 2 - 1 + 1 := by omega
        have he' : (n.factorization 2 : ℝ) ≤ ((n.factorization 2 - 1 : ℕ) : ℝ) + 1 :=
          by exact_mod_cast he
        have := mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ Real.log 2)
        linarith
      · simp [h2]
    _ ≤ _ := by
      rw [sum_add_distrib]
      gcongr
      rw [sum_ite_eq']
      split_ifs
      · exact le_rfl
      · positivity

theorem exists_deep_prime {S : Finset ℕ} {n : ℕ} {D : ℝ}
    (hS : n.primeFactors ⊆ S) (hD : 0 < D) (hd : D ≤ Real.log n - Real.log 2) :
    ∃ p ∈ S, D / (S.card : ℝ) ≤
      ((n.factorization p - (if p = 2 then 1 else 0) : ℕ) : ℝ) * Real.log p := by
  have hsum := hd.trans (log_sub_log_two_le_corrected S n hS)
  have hne : S.Nonempty := by
    by_contra! h
    simp [h] at hsum
    linarith
  apply exists_le_of_sum_le hne (f := fun _ ↦ D / (S.card : ℝ))
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hne.card_pos.ne')]
  exact hsum

end Erdos126

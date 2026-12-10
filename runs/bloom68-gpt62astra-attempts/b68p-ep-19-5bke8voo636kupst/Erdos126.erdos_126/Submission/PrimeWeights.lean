import Submission.KernelDefs

namespace Erdos126Aux

private lemma sum_factorization_log {S : Finset ℕ} {n : ℕ} (hs : n.primeFactors ⊆ S) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization n]
  exact (n.factorization.sum_of_support_subset hs (fun p t ↦ (t : ℝ) * Real.log p) (by simp)).symm

lemma weight_sum_le {S : Finset ℕ} {d r : ℕ} (hprime : ∀ p ∈ S, Nat.Prime p)
    (hd : 0 < d) (hdr : d ≤ r) (hs : r.primeFactors ⊆ S) :
    (∑ p ∈ S, (((d.factorization p : ℝ) - (r.factorization p : ℝ)) * Real.log p)) ≤ 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib, sum_factorization_log hs, sub_nonpos]
  calc
    _ ≤ ∑ p ∈ S ∪ d.primeFactors, (d.factorization p : ℝ) * Real.log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro p hp _
      have hp' : p.Prime := (Finset.mem_union.mp hp).elim (hprime p) Nat.prime_of_mem_primeFactors
      exact mul_nonneg (Nat.cast_nonneg _) hp'.log_pos.le
    _ = Real.log d := sum_factorization_log Finset.subset_union_right
    _ ≤ Real.log r := Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hdr)

private lemma sum_skip_log_le (S : Finset ℕ) :
    (∑ p ∈ S, (skip p : ℝ) * Real.log p) ≤ Real.log 2 := by
  simp only [skip, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Nat.cast_ofNat]
  split_ifs
  · exact le_rfl
  · exact Real.log_nonneg (by norm_num)

private lemma four_log_two_le {r : ℕ} (hr : 3 ≤ r) :
    4 * Real.log 2 ≤ 3 * Real.log r := by
  calc
    4 * Real.log 2 ≤ 3 * Real.log 3 := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        (Real.log_le_log (by norm_num : 0 < (2 : ℝ) ^ 4) (by norm_num : (2 : ℝ) ^ 4 ≤ 3 ^ 3))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) (by exact_mod_cast hr)) (by norm_num)

lemma exists_heavy {S : Finset ℕ} {r : ℕ} (hprime : ∀ p ∈ S, Nat.Prime p)
    (hr : 3 ≤ r) (hs : r.primeFactors ⊆ S) :
    ∃ p ∈ S, skip p < r.factorization p ∧
      Real.log r ≤ 4 * (S.card : ℝ) * ((r.factorization p - skip p : ℕ) : ℝ) * Real.log p := by
  let w (p : ℕ) : ℝ := ((r.factorization p - skip p : ℕ) : ℝ) * Real.log p
  have hsum : Real.log r ≤ (∑ p ∈ S, w p) + Real.log 2 := calc
    Real.log r = ∑ p ∈ S, (r.factorization p : ℝ) * Real.log p := (sum_factorization_log hs).symm
    _ ≤ ∑ p ∈ S, (w p + (skip p : ℝ) * Real.log p) := by
      apply Finset.sum_le_sum
      intro p hp
      dsimp only [w]
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hprime p hp).log_pos.le
      exact_mod_cast (show r.factorization p ≤ r.factorization p - skip p + skip p by omega)
    _ = (∑ p ∈ S, w p) + ∑ p ∈ S, (skip p : ℝ) * Real.log p := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl (sum_skip_log_le S)
  have hr' : 1 < r := by omega
  have hS : S.Nonempty := (Nat.nonempty_primeFactors.mpr hr').mono hs
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image w hS
  have hcard : ∑ q ∈ S, w q ≤ (S.card : ℝ) * w p := by
    simpa only [nsmul_eq_mul] using S.sum_le_card_nsmul w (w p) hmax
  have hbound : Real.log r ≤ 4 * ((S.card : ℝ) * w p) := by
    linarith only [hsum, four_log_two_le hr, hcard]
  refine ⟨p, hp, ?_, ?_⟩
  · by_contra! h
    have hpos : 0 < Real.log r := Real.log_pos (by exact_mod_cast hr')
    apply hpos.not_ge
    simpa [w, Nat.sub_eq_zero_of_le h] using hbound
  · simpa only [w, mul_assoc] using hbound

end Erdos126Aux

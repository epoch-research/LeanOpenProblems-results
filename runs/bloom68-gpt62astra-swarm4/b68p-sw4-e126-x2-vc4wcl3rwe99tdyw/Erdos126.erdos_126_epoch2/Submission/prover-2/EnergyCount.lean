import FormalConjecturesUtil

/-! # Prime-power levels and logarithmic factor counts -/

namespace Erdos126

theorem val_le_log_end {n H p : ℕ} (hp : p.Prime) (hn : 0 < n) (hH : n ≤ H) :
    n.factorization p ≤ Nat.log p H :=
  Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hn.ne').trans hH)

theorem log_end_mul_le {H p : ℕ} (hp : p.Prime) (hH : 0 < H) :
    (Nat.log p H : ℝ) * Real.log p ≤ Real.log H := by
  apply Real.le_log_of_pow_le (by exact_mod_cast hp.pos)
  exact_mod_cast Nat.pow_log_le_self p hH.ne'

theorem sum_lev_dvd {n H p : ℕ} (hp : p.Prime) (hn : 0 < n) (hH : n ≤ H) :
    (∑ t ∈ Finset.Icc 1 (Nat.log p H), (if p^t ∣ n then (1:ℝ) else 0)) =
      n.factorization p := by
  have hlevels : (Finset.Icc 1 (Nat.log p H)).filter (fun t => p ^ t ∣ n) =
      Finset.Icc 1 (n.factorization p) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization hn.ne']
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, h.2.trans (val_le_log_end hp hn hH)⟩, h.2⟩⟩
  rw [Finset.sum_boole, hlevels, Nat.card_Icc, Nat.add_sub_cancel]

theorem sum_log_factors_eq (S : Finset ℕ) (n : ℕ) (h : n.primeFactors ⊆ S) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization n]
  exact (n.factorization.sum_of_support_subset h (fun p t => (t : ℝ) * Real.log p)
    (by simp)).symm

theorem sum_log_factors_le (S : Finset ℕ) (n : ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  rw [← sum_log_factors_eq (S ∪ n.primeFactors) n Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

end Erdos126

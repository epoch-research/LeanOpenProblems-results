import Submission.PairDefs

/-! # Logarithmic sums of prime-factor multiplicities

A finset containing the prime factors of a natural number recovers its entire logarithm.
We use this to compare energies and to find a single large local contribution.
-/

namespace Erdos126

private lemma sum_factorization_log_eq (n : ℕ) {S : Finset ℕ} (hS : n.primeFactors ⊆ S) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization]
  exact (n.factorization.sum_of_support_subset hS (fun p e ↦ (e : ℝ) * Real.log p)
    (by simp)).symm

private lemma sum_factorization_log_le (n : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  calc
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p
        ≤ ∑ p ∈ S ∪ n.primeFactors, (n.factorization p : ℝ) * Real.log p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    _ = Real.log n := sum_factorization_log_eq n Finset.subset_union_right

/-- Covering the reduced sum's prime factors captures at least as much log mass
as is contributed by the reduced difference. -/
lemma total_energy_nonneg {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y)
    (S : Finset ℕ) (hS : (rsum x y).primeFactors ⊆ S) : 0 ≤ ∑ p ∈ S, energy p x y := by
  have hgx := Nat.gcd_dvd_left x y
  have hgy := Nat.gcd_dvd_right x y
  have hdvd : x.gcd y ∣ Nat.dist x y := Nat.dvd_add (Nat.dvd_sub hgx hgy) (Nat.dvd_sub hgy hgx)
  have hdpos : 0 < rdiff x y := Nat.div_pos (Nat.le_of_dvd (Nat.dist_pos_of_ne hxy) hdvd)
    (Nat.gcd_pos_of_pos_left y hx)
  have hdist : Nat.dist x y < x + y := by unfold Nat.dist; omega
  have hds : rdiff x y ≤ rsum x y := Nat.div_le_div_right hdist.le
  have hlog : Real.log (rdiff x y) ≤ Real.log (rsum x y) :=
    Real.log_le_log (Nat.cast_pos.mpr hdpos) (Nat.cast_le.mpr hds)
  simp only [energy, sub_mul, Finset.sum_sub_distrib, sub_nonneg]
  rw [sum_factorization_log_eq _ hS]
  exact (sum_factorization_log_le _ S).trans hlog

private lemma sum_delta_log_le (S : Finset ℕ) :
    ∑ p ∈ S, (delta p : ℝ) * Real.log p ≤ Real.log 2 := by
  simp only [delta, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Nat.cast_ofNat]
  split
  · exact le_rfl
  · exact Real.log_nonneg (by norm_num)

/-- At least one factor contributes the average lower bound even after discounting
one copy of the prime `2`. -/
lemma exists_heavy {H T : ℕ} (hH : 16 ≤ H) (hHT : H ≤ T^2) (S : Finset ℕ)
    (hS : T.primeFactors ⊆ S) : ∃ p ∈ S, Real.log H / (4 * (S.card : ℝ)) ≤
      ((T.factorization p : ℝ) - (delta p : ℝ)) * Real.log p := by
  have hH1 : 1 < H := by omega
  have hT : 1 < T := (Nat.one_lt_pow_iff (by decide : 2 ≠ 0)).mp (hH1.trans_le hHT)
  have hSne : S.Nonempty := Finset.Nonempty.mono hS (Nat.nonempty_primeFactors.mpr hT)
  have hhalf : Real.log H ≤ 2 * Real.log T := by
    have h : (H : ℝ) ≤ (T : ℝ)^2 := by exact_mod_cast hHT
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < H)) h
  have hquarter : 4 * Real.log 2 ≤ Real.log H := by
    have h : (2 : ℝ)^4 ≤ H := by exact_mod_cast (show 2^4 ≤ H from hH)
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by norm_num) h
  have hmass : Real.log H / 4 ≤
      ∑ p ∈ S, ((T.factorization p : ℝ) - (delta p : ℝ)) * Real.log p := by
    simp only [sub_mul, Finset.sum_sub_distrib, sum_factorization_log_eq T hS]
    linarith only [hhalf, hquarter, sum_delta_log_le S]
  apply Finset.exists_le_of_sum_le hSne
  calc
    ∑ _p ∈ S, Real.log H / (4 * (S.card : ℝ)) = Real.log H / 4 := by
      have hc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hSne).ne'
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp [hc]
    _ ≤ _ := hmass

end Erdos126

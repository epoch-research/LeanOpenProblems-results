import Submission.Basic

/-! # Logarithmic estimates from prime-factor support -/

namespace Erdos126Aux

/-- A set containing all prime factors recovers the full logarithm. -/
private lemma sum_factor_log_eq (S : Finset ℕ) (n : ℕ) (hs : n.primeFactors ⊆ S) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization n]
  exact (n.factorization.sum_of_support_subset hs (fun p t => (t : ℝ) * Real.log p)
    (by simp)).symm

/-- An arbitrary set captures at most the full logarithm. -/
private lemma sum_factor_log_le (S : Finset ℕ) (n : ℕ) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) ≤ Real.log n := calc
  _ ≤ ∑ p ∈ S ∪ n.primeFactors, (n.factorization p : ℝ) * Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  _ = _ := sum_factor_log_eq _ n Finset.subset_union_right

/-- The sum term is fully supported, whereas the distance term can only lose factors. -/
theorem total_energy_nonpos (S : Finset ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hs : (a+b).primeFactors ⊆ S) : (∑ p ∈ S, energy p a b) ≤ 0 := by
  have hd : Nat.dist a b < a + b := by unfold Nat.dist; omega
  have hlog : Real.log (Nat.dist a b) ≤ Real.log (a + b : ℕ) :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.dist_pos_of_ne hab)) (Nat.cast_le.mpr hd.le)
  simp only [energy, sub_mul, Finset.sum_sub_distrib, sum_factor_log_eq S (a + b) hs]
  exact sub_nonpos.mpr ((sum_factor_log_le S _).trans hlog)

/-- Discounting the valuation of `2`, with truncated subtraction, loses at most `log 2`. -/
private lemma log_sub_two_le_sum_weight (S : Finset ℕ) {a z : ℕ}
    (hs : (primSum a z).primeFactors ⊆ S) :
    Real.log (primSum a z) - Real.log 2 ≤ ∑ p ∈ S, weight p a z := calc
  _ ≤ (∑ p ∈ S, ((primSum a z).factorization p : ℝ) * Real.log p) -
        ∑ p ∈ S, ((2 : ℕ).factorization p : ℝ) * Real.log p := by
    rw [sum_factor_log_eq S _ hs]
    exact sub_le_sub_left (sum_factor_log_le S 2) _
  _ ≤ _ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← sub_mul, weight]
    refine mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr ?_) (Real.log_natCast_nonneg p)
    exact_mod_cast (le_tsub_add (b := (primSum a z).factorization p) (a := (2 : ℕ).factorization p))

/-- If the squared primitive sum reaches `Q`, some member of the support carries
at least a `1 / (4 * S.card)` share of `log Q`. -/
theorem exists_heavy (S : Finset ℕ) {Q a z : ℕ} (ha : 0 < a) (hz : 0 < z)
    (hQ : 16 ≤ Q) (hQr : Q ≤ (primSum a z)^2) (hs : (a+z).primeFactors ⊆ S) :
    ∃ p ∈ S, Real.log (Q:ℝ) ≤ 4 * (S.card:ℝ) * weight p a z := by
  have hd : primSum a z ∣ a + z :=
    Nat.div_dvd_of_dvd (Nat.dvd_add (Nat.gcd_dvd_left a z) (Nat.gcd_dvd_right a z))
  have hs' := (Nat.primeFactors_mono hd (add_pos ha hz).ne').trans hs
  have hQone : (1 : ℝ) < Q := by exact_mod_cast (show 1 < Q by omega)
  have hlo : 4 * Real.log 2 ≤ Real.log Q := by
    have h : (2 : ℝ)^4 ≤ Q := by exact_mod_cast hQ
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by norm_num) h
  have hhi : Real.log Q ≤ 2 * Real.log (primSum a z) := by
    have h : (Q : ℝ) ≤ (primSum a z : ℝ)^2 := by exact_mod_cast hQr
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (zero_lt_one.trans hQone) h
  have hsum : Real.log Q ≤ 4 * ∑ p ∈ S, weight p a z := by
    linarith only [hlo, hhi, log_sub_two_le_sum_weight S hs']
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ((Real.log_pos hQone).not_ge (by simpa using hsum)).elim
  · obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun q => weight q a z) hS
    have hbound : (∑ q ∈ S, weight q a z) ≤ (S.card : ℝ) * weight p a z := by
      simpa only [nsmul_eq_mul] using S.sum_le_card_nsmul _ _ hmax
    refine ⟨p, hp, ?_⟩
    rw [mul_assoc]
    exact hsum.trans (mul_le_mul_of_nonneg_left hbound (by norm_num))

end Erdos126Aux

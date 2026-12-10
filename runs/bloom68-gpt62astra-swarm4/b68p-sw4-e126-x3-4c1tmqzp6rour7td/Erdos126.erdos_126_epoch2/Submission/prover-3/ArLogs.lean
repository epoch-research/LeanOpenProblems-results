import Submission.Ht
import Submission.ArDefs

/-! # Logarithms of the reduced sums and differences -/

namespace E126Aux

private lemma arlog_maxDiv_pos {a b : ℕ} (ha : 0 < a) : 0 < max a b / a.gcd b :=
  Nat.div_pos ((Nat.gcd_le_left b ha).trans (le_max_left a b)) (Nat.gcd_pos_of_pos_left b ha)

private lemma arlog_gcd_dvd_add (a b : ℕ) : a.gcd b ∣ a + b :=
  Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

private lemma arlog_redPlus_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < redPlus a b :=
  Nat.div_pos (Nat.le_of_dvd (add_pos ha hb) (arlog_gcd_dvd_add a b))
    (Nat.gcd_pos_of_pos_left b ha)

private lemma arlog_redMinus_pos {a b : ℕ} (ha : 0 < a) (hab : a ≠ b) : 0 < redMinus a b := by
  have h₁ := Nat.gcd_dvd_left a b
  have h₂ := Nat.gcd_dvd_right a b
  have h : a.gcd b ∣ Nat.dist a b := Nat.dvd_add (Nat.dvd_sub h₁ h₂) (Nat.dvd_sub h₂ h₁)
  exact Nat.div_pos (Nat.le_of_dvd (Nat.dist_pos_of_ne hab) h) (Nat.gcd_pos_of_pos_left b ha)

private lemma arlog_maxDiv_le_redPlus (a b : ℕ) : max a b / a.gcd b ≤ redPlus a b :=
  Nat.div_le_div_right (max_le (by omega) (by omega) : max a b ≤ a + b)

private lemma arlog_redPlus_cap (a b : ℕ) : redPlus a b ≤ 2 * (max a b / a.gcd b) := by
  have hd : a.gcd b ∣ max a b := by
    rcases le_total a b with h | h
    · simpa only [max_eq_right h] using Nat.gcd_dvd_right a b
    · simpa only [max_eq_left h] using Nat.gcd_dvd_left a b
  calc
    redPlus a b ≤ (2 * max a b) / a.gcd b := Nat.div_le_div_right (by omega : a + b ≤ 2 * max a b)
    _ = _ := Nat.mul_div_assoc _ hd

private lemma arlog_log_eq_fact {P : Finset ℕ} {n : ℕ} (hs : n.primeFactors ⊆ P) :
    Real.log n = ∑ p ∈ P, (n.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization n]
  exact Finsupp.sum_of_support_subset _ (by simpa only [Nat.support_factorization] using hs) _
    (by simp)

private lemma arlog_fact_partial_le_log (P : Finset ℕ) (n : ℕ) :
    (∑ p ∈ P, (n.factorization p : ℝ) * Real.log p) ≤ Real.log n := by
  rw [arlog_log_eq_fact (P := P ∪ n.primeFactors) (n := n) Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun p _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))

private lemma arlog_log_redPlus_eq {P : Finset ℕ} {a b : ℕ}
    (hsum : a + b ≠ 0) (hs : (a + b).primeFactors ⊆ P) :
    Real.log (redPlus a b) = ∑ p ∈ P, ((redPlus a b).factorization p : ℝ) * Real.log p :=
  arlog_log_eq_fact ((Nat.primeFactors_mono (Nat.div_dvd_of_dvd (arlog_gcd_dvd_add a b)) hsum).trans hs)

private lemma arlog_sum_trim_le (P : Finset ℕ) :
    (∑ p ∈ P, (trim p : ℝ) * Real.log p) ≤ Real.log 2 := by
  have hw (p : ℕ) : (trim p : ℝ) * Real.log p = if p = 2 then Real.log 2 else 0 := by
    by_cases hp : p = 2 <;> simp [trim, hp]
  simp_rw [hw]
  by_cases h : 2 ∈ P <;> simp [h, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

theorem ht_le {P : Finset ℕ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : (a + b).primeFactors ⊆ P) :
    ht a b ≤ (∑ p ∈ P, (plusDepth p a b : ℝ) * Real.log p) + Real.log 2 := by
  calc
    ht a b ≤ Real.log (redPlus a b) :=
      Real.log_le_log (Nat.cast_pos.mpr (arlog_maxDiv_pos ha))
        (Nat.cast_le.mpr (arlog_maxDiv_le_redPlus a b))
    _ = ∑ p ∈ P, ((redPlus a b).factorization p : ℝ) * Real.log p :=
      arlog_log_redPlus_eq (add_pos ha hb).ne' hs
    _ ≤ ∑ p ∈ P, ((plusDepth p a b : ℝ) + trim p) * Real.log p := by
      refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg p)
      exact_mod_cast (show (redPlus a b).factorization p ≤ plusDepth p a b + trim p by
        unfold plusDepth; omega)
    _ = (∑ p ∈ P, (plusDepth p a b : ℝ) * Real.log p) + ∑ p ∈ P, (trim p : ℝ) * Real.log p := by
      simp only [add_mul, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add le_rfl (arlog_sum_trim_le P)

theorem cap_bound {p a b : ℕ} (hp : Nat.Prime p) (ha : 0 < a) (hb : 0 < b) :
    (plusDepth p a b : ℝ) * Real.log p ≤ ht a b + Real.log 2 := by
  calc
    (plusDepth p a b : ℝ) * Real.log p ≤ ((redPlus a b).factorization p : ℝ) * Real.log p :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
        (Real.log_nonneg (by exact_mod_cast hp.one_le))
    _ ≤ Real.log (redPlus a b) := by
      simpa only [Finset.sum_singleton] using arlog_fact_partial_le_log {p} (redPlus a b)
    _ ≤ Real.log (2 * ((max a b / a.gcd b : ℕ) : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr (arlog_redPlus_pos ha hb)) (by exact_mod_cast arlog_redPlus_cap a b)
    _ = _ := by
      rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (arlog_maxDiv_pos ha).ne'), ht, add_comm]

theorem sum_fact_red {P : Finset ℕ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hs : (a + b).primeFactors ⊆ P) :
    (∑ p ∈ P, ((redMinus a b).factorization p : ℝ) * Real.log p) ≤
      ∑ p ∈ P, ((redPlus a b).factorization p : ℝ) * Real.log p := by
  calc
    _ ≤ Real.log (redMinus a b) := arlog_fact_partial_le_log P _
    _ ≤ Real.log (redPlus a b) := by
      apply Real.log_le_log (Nat.cast_pos.mpr (arlog_redMinus_pos ha hab))
      exact Nat.cast_le.mpr (Nat.div_le_div_right (by unfold Nat.dist; omega : Nat.dist a b ≤ a + b))
    _ = _ := arlog_log_redPlus_eq (add_pos ha hb).ne' hs

end E126Aux

import Submission.DiffBounds
/-! Logarithmic prime weights of a normalized sum, and selection of a deep prime. -/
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
  exact sum_le_sum_of_subset_of_nonneg subset_union_right fun p _ _ ↦ mul_nonneg (by positivity) (Real.log_natCast_nonneg p)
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
        have he' : (n.factorization 2 : ℝ) ≤ ((n.factorization 2 - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast he
        have := mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ Real.log 2)
        linarith
      · simp [h2]
    _ ≤ _ := by
      rw [sum_add_distrib]; gcongr
      rw [sum_ite_eq']; split_ifs
      · exact le_rfl
      · positivity
theorem exists_deep_prime {S : Finset ℕ} {n : ℕ} {D : ℝ}
    (hS : n.primeFactors ⊆ S) (hD : 0 < D) (hd : D ≤ Real.log n - Real.log 2) :
    ∃ p ∈ S, D / (S.card : ℝ) ≤ ((n.factorization p - (if p = 2 then 1 else 0) : ℕ) : ℝ) * Real.log p := by
  have hsum := hd.trans (log_sub_log_two_le_corrected S n hS)
  have hne : S.Nonempty := by
    by_contra! h; simp [h] at hsum; linarith
  apply exists_le_of_sum_le hne (f := fun _ ↦ D / (S.card : ℝ))
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hne.card_pos.ne')]
  exact hsum
theorem sum_kern_lt_zero_of_subset {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hS : (nsum a b).primeFactors ⊆ S) :
    (∑ p ∈ S, kern p a b) < 0 := by
  simp only [kern, sub_mul, Finset.sum_sub_distrib, sum_factor_log_eq S (nsum a b) hS, sub_neg]
  refine (sum_factor_log_le S (ndiff a b)).trans_lt (Real.log_lt_log ?_ ?_)
  · exact_mod_cast (ndiff_pos_of_ne ha hab)
  · exact_mod_cast (ndiff_lt_nsum ha hb)
theorem sum_kern_le_zero_of_subset {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hS : (nsum a b).primeFactors ⊆ S) :
    (∑ p ∈ S, kern p a b) ≤ 0 := (sum_kern_lt_zero_of_subset ha hb hab hS).le
theorem select_deep {M x y : ℕ} {S : Finset ℕ}
    (hM : 16 < M) (hfar : M ≤ (nsum x y) ^ 2) (_hx : 0 < x) (_hy : 0 < y)
    (hs : (nsum x y).primeFactors ⊆ S) :
    ∃ p ∈ S, 0 < depth p x y ∧ Real.log M ≤ 4 * (S.card : ℝ) * score p x y := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have h1 : Real.log M ≤ 2 * Real.log (nsum x y) := by
    calc
      _ ≤ Real.log (((nsum x y : ℕ) : ℝ) ^ 2) := Real.log_le_log hMpos (by exact_mod_cast hfar)
      _ = _ := by rw [Real.log_pow]; norm_num
  have h2 : 4 * Real.log 2 ≤ Real.log (M : ℝ) := by
    calc
      _ = Real.log ((2 : ℝ)^4) := (Real.log_pow (2:ℝ) 4).symm
      _ ≤ _ := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2^4 ≤ M by omega))
  obtain ⟨p, hp, h⟩ := exists_deep_prime (D:=Real.log M / 4) hs (by positivity) (by linarith)
  change Real.log M / 4 / (S.card : ℝ) ≤ score p x y at h
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
  have hw := (div_le_iff₀ hcard).mp h
  refine ⟨p, hp, ?_, by linarith⟩
  by_contra! hz
  obtain hz' : depth p x y = 0 := Nat.le_zero.mp hz
  simp [score, hz'] at hw
  linarith
end Erdos126

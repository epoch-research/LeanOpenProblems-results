import FormalConjecturesUtil

/-! Logarithmic factorization bounds for a family of simultaneous good partners. -/

noncomputable section

open scoped BigOperators

namespace Erdos126

abbrev WVal (n p : ℕ) : ℝ := (n.factorization p : ℝ) * Real.log p

abbrev WGood (S : Finset ℕ) (x c : ℕ) (E : ℝ) : Prop := ∀ q ∈ S,
  WVal (x+c) q ≤ WVal (x.gcd c) q + (if q=2 then Real.log 2 else 0) + E

theorem wval_sum_eq (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) (hS : n.primeFactors ⊆ S) :
    ∑ p ∈ S, WVal n p = Real.log (n:ℝ) := by
  classical
  have hf : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  calc
    ∑ p ∈ S, WVal n p = ∑ p ∈ n.primeFactors, WVal n p := by
      symm
      apply Finset.sum_subset hS
      intro p hp hp'
      have hh : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp'
      simp [WVal, hh]
    _ = Real.log (∏ p ∈ n.primeFactors, (p:ℝ) ^ n.factorization p) := by
      rw [Real.log_prod]
      · simp [Real.log_pow, WVal]
      · intro p hp
        exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ = Real.log (n:ℝ) := congrArg _ hf.symm

theorem wval_sum_le (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ S, WVal n p ≤ Real.log (n:ℝ) := by
  classical
  rw [← wval_sum_eq (S ∪ n.primeFactors) hn Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

lemma wval_le_of_dvd {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (h : n ∣ m) (p : ℕ) :
    WVal n p ≤ WVal m p := by
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
  exact_mod_cast (Nat.factorization_le_iff_dvd hn hm).2 h p

lemma wval_good_sum (S : Finset ℕ) {x c : ℕ} {E : ℝ} (hx : x ≠ 0)
    (hS : (x+c).primeFactors ⊆ S) (hg : WGood S x c E) :
    Real.log ((x+c:ℕ):ℝ) ≤ (∑ p ∈ S, WVal (x.gcd c) p) + (S.card:ℝ)*E + Real.log 2 := by
  rw [← wval_sum_eq S (by omega) hS]
  have hsum := Finset.sum_le_sum hg
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have htwo : (∑ q ∈ S, (if q = 2 then Real.log 2 else 0)) ≤ Real.log 2 := by
    simp only [Finset.sum_ite_eq']
    split_ifs <;> first | rfl | positivity
  linarith

theorem witness_ineqs (S : Finset ℕ) {M c : ℕ} {E : ℝ} (hM : M ≠ 0) (hc : c ≠ 0)
    (hSM : (M+c).primeFactors ⊆ S) (hgM : WGood S M c E)
    (hPiv : ∀ p ∈ S, ∃ x : ℕ, x ≠ 0 ∧ ¬ p ∣ x ∧ (x+c).primeFactors ⊆ S ∧ WGood S x c E) :
    Real.log (M:ℝ) ≤ Real.log (c:ℝ) + (S.card:ℝ)*E + Real.log 2 ∧
    Real.log (c:ℝ) ≤ (∑ p ∈ S, WVal c p) + (S.card:ℝ)*E + Real.log 2 ∧
    ∀ p ∈ S, WVal c p ≤ (S.card:ℝ)*E + Real.log 2 := by
  classical
  have hbase {x : ℕ} (hx : x ≠ 0) (hSx : (x+c).primeFactors ⊆ S) (hgx : WGood S x c E) :
      Real.log (c:ℝ) ≤ (∑ q ∈ S, WVal (x.gcd c) q) + (S.card:ℝ)*E + Real.log 2 :=
    (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hc) (by exact_mod_cast Nat.le_add_left c x)).trans (wval_good_sum _ hx hSx hgx)
  have hgcd {x : ℕ} (p : ℕ) : WVal (x.gcd c) p ≤ WVal c p :=
    wval_le_of_dvd (Nat.gcd_pos_of_pos_right x (Nat.pos_of_ne_zero hc)).ne' hc (Nat.gcd_dvd_right x c) p
  have hle : (∑ p ∈ S, WVal (M.gcd c) p) ≤ (∑ p ∈ S, WVal c p) :=
    Finset.sum_le_sum fun p _ ↦ hgcd p
  constructor
  · calc Real.log (M:ℝ) ≤ Real.log ((M+c:ℕ):ℝ) :=
          Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hM) (by exact_mod_cast Nat.le_add_right M c)
         _ ≤ _ := by linarith [wval_good_sum _ hM hSM hgM, wval_sum_le S hc]
  constructor
  · linarith [hbase hM hSM hgM]
  · intro p hp
    obtain ⟨x, hx, hpx, hSx, hgx⟩ := hPiv p hp
    have nz : (x.gcd c).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h ↦ hpx (dvd_trans h (Nat.gcd_dvd_left x c)))
    have hdel : (∑ q ∈ S, WVal (x.gcd c) q) + WVal c p ≤ ∑ q ∈ S, WVal c q := by
      rw [← Finset.sum_erase_add _ _ hp, ← Finset.sum_erase_add S (WVal c) hp]
      simp only [WVal, nz, Nat.cast_zero, zero_mul, add_zero]
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro q _
      exact hgcd q
    linarith [hbase hx hSx hgx, wval_sum_le S hc]

end Erdos126

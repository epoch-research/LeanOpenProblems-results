import Mathlib

namespace Erdos1057

open Finset

/-- The expansion sums the reciprocals of distinct squarefree divisors of `n`. -/
private lemma prime_product_add_inv_le (n : ℕ) (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, (1 + (p : ℝ)⁻¹)) ≤ 1 + Real.log n := by
  let d (s : Finset ℕ) := ∏ p ∈ s, p
  have hfac : ∀ s ∈ n.primeFactors.powerset, (d s).primeFactors = s := by
    intro s hs
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  have hinj : Set.InjOn d ↑n.primeFactors.powerset := by
    intro s hs t ht hst
    exact (hfac s hs).symm.trans ((congrArg Nat.primeFactors hst).trans (hfac t ht))
  have hsub : n.primeFactors.powerset.image d ⊆ Icc 1 n := by
    intro k hk
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hk
    have hd : d s ∣ n :=
      (prod_dvd_prod_of_subset _ _ (fun p => p) (mem_powerset.mp hs)).trans
        (Nat.prod_primeFactors_dvd n)
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩
  refine le_trans ?_ (harmonic_le_one_add_log n)
  rw [prod_one_add, harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  calc
    _ = ∑ k ∈ n.primeFactors.powerset.image d, (k : ℝ)⁻¹ := by
      rw [sum_image hinj]
      simp only [d, Nat.cast_prod, prod_inv_distrib]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)

private lemma inv_sq_product_Icc (n : ℕ) (hn : 1 ≤ n) :
    (∏ k ∈ Icc 2 n, (1 - ((k : ℝ)⁻¹) ^ 2)) = ((n : ℝ) + 1) / (2 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Icc_eq_empty_of_lt (by decide : (1 : ℕ) < 2)]
  | succ n hn ih =>
    rw [prod_Icc_succ_top (show 2 ≤ n + 1 by omega), ih]
    push_cast
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    field_simp
    ring

/-- Including the remaining integers from `2` to `n` only decreases the product. -/
private lemma half_le_prime_product_sub_inv_sq (n : ℕ) (hn : 0 < n) :
    (1 : ℝ) / 2 ≤ ∏ p ∈ n.primeFactors, (1 - ((p : ℝ)⁻¹) ^ 2) := by
  calc
    (1 : ℝ) / 2 ≤ ∏ k ∈ Icc 2 n, (1 - ((k : ℝ)⁻¹) ^ 2) := by
      rw [inv_sq_product_Icc n hn]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp
      linarith
    _ ≤ _ := by
      apply prod_le_prod_of_subset_of_le_one
      · intro p hp
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le, Nat.le_of_mem_primeFactors hp⟩
      · intro k hk
        have hk' : (1 : ℝ) ≤ k := by
          exact_mod_cast le_trans (by decide : (1 : ℕ) ≤ 2) (mem_Icc.mp hk).1
        rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ hk'
      · exact fun _ _ _ => sub_le_self _ (sq_nonneg _)

theorem log_totient_estimate (n : ℕ) (hn : 0 < n) :
    (n : ℝ) ≤ 2 * (1 + Real.log n) * (n.totient : ℝ) := by
  have hphi : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  have hprod : (n.totient : ℝ) * (∏ p ∈ n.primeFactors, (1 + (p : ℝ)⁻¹)) =
      n * ∏ p ∈ n.primeFactors, (1 - ((p : ℝ)⁻¹) ^ 2) := by
    rw [hphi, mul_assoc, ← prod_mul_distrib]
    apply congrArg ((n : ℝ) * ·)
    exact prod_congr rfl (fun _ _ => by ring)
  calc
    (n : ℝ) = 2 * ((n : ℝ) * (1 / 2)) := by ring
    _ ≤ 2 * ((n : ℝ) * ∏ p ∈ n.primeFactors, (1 - ((p : ℝ)⁻¹) ^ 2)) := by
      gcongr
      exact half_le_prime_product_sub_inv_sq n hn
    _ = 2 * ((n.totient : ℝ) * ∏ p ∈ n.primeFactors, (1 + (p : ℝ)⁻¹)) := by rw [hprod]
    _ ≤ 2 * ((n.totient : ℝ) * (1 + Real.log n)) := by
      gcongr
      exact prime_product_add_inv_le n hn
    _ = _ := by ring

end Erdos1057

import Mathlib

/-! # A power bound for the divisor count

Local adaptation of the shared `divisorproof` (f-6). We compare the divisor
count and the real power prime by prime. Only primes below a cutoff depending
on the exponent contribute to the multiplicative constant.
-/

namespace Erdos773.LongRows.RepBound

/-- For every positive exponent, the number of divisors is bounded by a constant
multiple of the corresponding power. -/
theorem divisor_bound (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ e := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 : ℝ) ^ e⁻¹)
  let d : ℝ := min 1 ((2 : ℝ) ^ e - 1)
  have hd : 0 < d := lt_min zero_lt_one (sub_pos.mpr (Real.one_lt_rpow (by norm_num) he))
  have hd1 : d ≤ 1 := min_le_left _ _
  let w (p : ℕ) : ℝ := if p ∈ Finset.range K then d⁻¹ else 1
  -- Each prime below the cutoff costs at most one extra factor of d⁻¹.
  have hlocal (p k : ℕ) (hp : p.Prime) :
      (k : ℝ) + 1 ≤ w p * ((p : ℝ) ^ e) ^ k := by
    by_cases h : p ∈ Finset.range K
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hdsub : d ≤ (p : ℝ) ^ e - 1 := (min_le_right _ _).trans
        (sub_le_sub_right (Real.rpow_le_rpow (by norm_num) hp2 he.le) _)
      have hbern := one_add_mul_sub_le_pow
        (show -(1 : ℝ) ≤ (p : ℝ) ^ e by linarith [Real.rpow_nonneg (Nat.cast_nonneg p) e]) k
      simp only [w, if_pos h]
      rw [← div_eq_inv_mul, le_div_iff₀ hd]
      calc
        ((k : ℝ) + 1) * d = (k : ℝ) * d + d := by ring
        _ ≤ k * ((p : ℝ) ^ e - 1) + 1 := add_le_add
          (mul_le_mul_of_nonneg_left hdsub (Nat.cast_nonneg k)) hd1
        _ ≤ _ := by linarith only [hbern]
    · have hKp : K ≤ p := Nat.le_of_not_gt (fun hlt ↦ h (Finset.mem_range.mpr hlt))
      have hpbig : 2 ≤ (p : ℝ) ^ e :=
        (Real.rpow_inv_le_iff_of_pos (by norm_num) (Nat.cast_nonneg p) he).mp
          (hK.le.trans (Nat.cast_le.mpr hKp))
      simp only [w, if_neg h, one_mul]
      calc
        (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self : k < 2 ^ k)
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hpbig k
  refine ⟨d⁻¹ ^ K, pow_pos (inv_pos.mpr hd) _, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow he.ne']
  have hw : (∏ p ∈ n.primeFactors, w p) ≤ d⁻¹ ^ K := by
    simp only [w, Finset.prod_ite_mem, Finset.prod_const]
    apply pow_le_pow_right₀ ((one_le_inv₀ hd).mpr hd1)
    exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_range _)
  have hprod : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ e) ^ n.factorization p) = (n : ℝ) ^ e := by
    calc
      _ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ e :=
        Finset.prod_congr rfl fun p _ ↦ Real.rpow_pow_comm (Nat.cast_nonneg p) _ _
      _ = (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) ^ e :=
        Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity) _
      _ = _ := congrArg (fun x : ℝ ↦ x ^ e) (by exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm)
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      simp [Nat.card_divisors hn]
    _ ≤ ∏ p ∈ n.primeFactors, w p * ((p : ℝ) ^ e) ^ n.factorization p :=
      Finset.prod_le_prod (fun _ _ ↦ by positivity) fun p hp ↦
        hlocal p _ (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ n.primeFactors, w p) * (n : ℝ) ^ e := by rw [Finset.prod_mul_distrib, hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (Nat.cast_nonneg n) _)

end Erdos773.LongRows.RepBound

import Submission.CubicArithmetic

/-!
# An unconditional subpolynomial bound for sums of two cubes

The constants in the divisor estimate below depend on the exponent.
This does not assert a uniform polylogarithmic bound.
-/

open AdditiveCombinatorics Asymptotics Filter

namespace Erdos829.Arithmetic

private theorem succ_pow_le_factorial_geometric (e k : ℕ) :
    (e + 1) ^ k ≤ (k.factorial * 2 ^ k) * 2 ^ e := by
  calc
    (e + 1) ^ k ≤ (e + 1).ascFactorial k := Nat.pow_succ_le_ascFactorial _ _
    _ = k.factorial * (e + k).choose k := Nat.ascFactorial_eq_factorial_mul_choose _ _
    _ ≤ k.factorial * 2 ^ (e + k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = (k.factorial * 2 ^ k) * 2 ^ e := by rw [pow_add]; ring

/-- An explicit, exponent-dependent bound for the divisor function. -/
theorem divisors_card_pow_le (k n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ^ k ≤ (k.factorial * 2 ^ k) ^ (2 ^ k) * n := by
  let C := k.factorial * 2 ^ k
  let B := 2 ^ k
  have hC : 1 ≤ C := by
    dsimp [C]
    exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero k)
      (pow_ne_zero k (by decide)))
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1) ^ k ≤ (if p < B then C else 1) * p ^ n.factorization p := by
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < B
    · rw [if_pos hsmall]
      exact (succ_pow_le_factorial_geometric _ _).trans
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hp2 _))
    · rw [if_neg hsmall, one_mul]
      calc
        (n.factorization p + 1) ^ k ≤ (2 ^ n.factorization p) ^ k :=
          Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _
        _ = B ^ n.factorization p := by dsimp [B]; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_left (by omega) _
  have hcard : (n.primeFactors.filter (fun p => p < B)).card ≤ B := by
    calc
      (n.primeFactors.filter (fun p => p < B)).card ≤ (Finset.range B).card :=
        Finset.card_le_card (by intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = B := Finset.card_range B
  have hprod : (∏ p ∈ n.primeFactors, if p < B then C else 1) =
      C ^ (n.primeFactors.filter (fun p => p < B)).card := by
    rw [Finset.prod_ite]
    simp
  calc
    n.divisors.card ^ k = ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ k := by
      rw [Nat.card_divisors hn, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (if p < B then C else 1) * p ^ n.factorization p :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hfactor
    _ = C ^ (n.primeFactors.filter (fun p => p < B)).card * n := by
      rw [Finset.prod_mul_distrib, hprod, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ C ^ B * n := Nat.mul_le_mul_right n (Nat.pow_le_pow_right hC hcard)

/-- A fully explicit power estimate for the representation count. -/
theorem sumRep_pow_le (k n : ℕ) (hn : n ≠ 0) :
    sumRep cubeSet n ^ k ≤ 2 ^ k * (k.factorial * 2 ^ k) ^ (2 ^ k) * n := by
  calc
    sumRep cubeSet n ^ k ≤ (2 * n.divisors.card) ^ k :=
      Nat.pow_le_pow_left (sumRep_le_twice_divisors hn) k
    _ = 2 ^ k * n.divisors.card ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * ((k.factorial * 2 ^ k) ^ (2 ^ k) * n) :=
      Nat.mul_le_mul_left _ (divisors_card_pow_le k n hn)
    _ = 2 ^ k * (k.factorial * 2 ^ k) ^ (2 ^ k) * n := by ring

/-- Each fixed reciprocal-power bound has a constant depending on its exponent. -/
theorem divisors_card_isBigO_rpow_inv (k : ℕ) (hk : k ≠ 0) :
    (fun n : ℕ => (n.divisors.card : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (k : ℝ)⁻¹) := by
  let K := (k.factorial * 2 ^ k) ^ (2 ^ k)
  apply Asymptotics.IsBigO.of_bound ((K : ℝ) ^ (k : ℝ)⁻¹)
  refine Filter.eventually_atTop.mpr ⟨1, ?_⟩
  intro n hn
  have hpow : (n.divisors.card : ℝ) ^ k ≤ (K : ℝ) * n := by
    exact_mod_cast divisors_card_pow_le k n (by omega)
  have h := Real.rpow_le_rpow (by positivity) hpow
    (show 0 ≤ (k : ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) hk,
    Real.mul_rpow (by positivity) (by positivity)] at h
  simpa only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using h

private theorem natCast_rpow_isLittleO_of_lt {a b : ℝ} (hab : a < b) :
    (fun n : ℕ => (n : ℝ) ^ a) =o[atTop] (fun n : ℕ => (n : ℝ) ^ b) := by
  have hzero : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ b = 0 → (n : ℝ) ^ a = 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact fun h => False.elim ((Real.rpow_pos_of_pos hpos b).ne' h)
  apply (Asymptotics.isLittleO_iff_tendsto' hzero).mpr
  have hlim := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  change (n : ℝ) ^ (-(b - a)) = (n : ℝ) ^ a / (n : ℝ) ^ b
  rw [show -(b - a) = a - b by ring, Real.rpow_sub hpos]

/-- The classical subpolynomial estimate for the divisor function. -/
theorem divisors_card_isLittleO_rpow {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ => (n.divisors.card : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ ε) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : 0 < (k : ℝ) := lt_trans (by positivity) hk
  have hk0 : k ≠ 0 := by exact_mod_cast hkpos.ne'
  have he : (k : ℝ)⁻¹ < ε := by
    simpa only [one_div] using (one_div_lt hkpos hε).mpr hk
  exact (divisors_card_isBigO_rpow_inv k hk0).trans_isLittleO
    (natCast_rpow_isLittleO_of_lt he)

/-- The number of representations as two nonnegative cubes is smaller than
 every positive power of `n`. This is weaker than the conjectured logarithmic bound. -/
theorem sumRep_isLittleO_rpow {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ => (sumRep cubeSet n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ ε) := by
  have hdiv : (fun n : ℕ => (sumRep cubeSet n : ℝ)) =O[atTop]
      (fun n : ℕ => (n.divisors.card : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 2
    refine Filter.eventually_atTop.mpr ⟨1, ?_⟩
    intro n hn
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast sumRep_le_twice_divisors (by omega : n ≠ 0)
  exact hdiv.trans_isLittleO (divisors_card_isLittleO_rpow hε)

end Erdos829.Arithmetic

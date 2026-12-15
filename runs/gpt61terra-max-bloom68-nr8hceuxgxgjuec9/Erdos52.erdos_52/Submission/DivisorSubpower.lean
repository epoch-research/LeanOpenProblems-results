import Mathlib

/-!
# A uniform subpower bound for the divisor function

This is a self-contained auxiliary result, using only Mathlib.  For each positive
integer `k`, it first proves the elementary estimate
`τ(n)^k ≤ (k^k)^(2^k) * n`.  The prime-factorization formula for `τ(n)` is
combined with the uniform inequality `(e+1)^k ≤ k^k * 2^e` for small primes;
for primes `p ≥ 2^k`, `(e+1)^k ≤ p^e` is enough.  Taking `k` sufficiently
large gives the usual bound `τ(n) ≪ n^η` for any `η > 0`.
-/

open scoped BigOperators

namespace DivisorSubpower

/-- A uniform elementary form of exponential domination of a polynomial. -/
private theorem succ_pow_le_k_pow_mul_two_pow (k e : ℕ) (hk : 0 < k) :
    (e + 1) ^ k ≤ k ^ k * 2 ^ e := by
  have hdiv : e + 1 ≤ k * (e / k + 1) := by
    have h₁ := Nat.div_add_mod e k
    have h₂ := Nat.mod_lt e hk
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  have htwo : e / k + 1 ≤ 2 ^ (e / k) := by
    exact Nat.succ_le_iff.mpr Nat.lt_two_pow_self
  calc
    (e + 1) ^ k ≤ (k * (e / k + 1)) ^ k := Nat.pow_le_pow_left hdiv k
    _ = k ^ k * (e / k + 1) ^ k := mul_pow _ _ _
    _ ≤ k ^ k * (2 ^ (e / k)) ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htwo k)
    _ = k ^ k * 2 ^ ((e / k) * k) := by rw [pow_mul]
    _ ≤ k ^ k * 2 ^ e :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self e k))

/-- At a sufficiently large base the extra constant is unnecessary. -/
private theorem succ_pow_le_prime_pow_of_large (k e p : ℕ) (hp : 2 ^ k ≤ p) :
    (e + 1) ^ k ≤ p ^ e := by
  have htwo : e + 1 ≤ 2 ^ e := Nat.succ_le_iff.mpr Nat.lt_two_pow_self
  calc
    (e + 1) ^ k ≤ (2 ^ e) ^ k := Nat.pow_le_pow_left htwo k
    _ = (2 ^ k) ^ e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm e k]
    _ ≤ p ^ e := Nat.pow_le_pow_left hp e

/-- A completely explicit integer-power estimate, valid even at `n = 0`. -/
theorem divisors_card_pow_le (k n : ℕ) (hk : 0 < k) :
    n.divisors.card ^ k ≤ ((k ^ k) ^ (2 ^ k)) * n := by
  classical
  by_cases hn : n = 0
  · simp [hn, Nat.ne_of_gt hk]
  have hsmall_card : (n.primeFactors.filter (fun p => p < 2 ^ k)).card ≤ 2 ^ k := by
    calc
      _ ≤ (Finset.range (2 ^ k)).card := Finset.card_le_card (by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = 2 ^ k := Finset.card_range _
  have hsmall_prod :
      (∏ p ∈ n.primeFactors, if p < 2 ^ k then k ^ k else 1) ≤
        (k ^ k) ^ (2 ^ k) := by
    rw [← Finset.prod_filter (fun p : ℕ => p < 2 ^ k) (fun _ => k ^ k),
      Finset.prod_const]
    exact Nat.pow_le_pow_right (pow_pos hk _) hsmall_card
  have hfactor : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      (Nat.prod_factorization_pow_eq_self hn)
  have hprime (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1) ^ k ≤
        (if p < 2 ^ k then k ^ k else 1) * p ^ n.factorization p := by
    have hp₂ : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hs : p < 2 ^ k
    · simp only [if_pos hs]
      exact (succ_pow_le_k_pow_mul_two_pow k _ hk).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp₂ _))
    · simp only [if_neg hs, one_mul]
      exact succ_pow_le_prime_pow_of_large k _ p (le_of_not_gt hs)
  calc
    n.divisors.card ^ k = ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ k := by
      rw [Nat.card_divisors hn, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < 2 ^ k then k ^ k else 1) * p ^ n.factorization p := by
      apply Finset.prod_le_prod
      · intro i hi; exact Nat.zero_le _
      · exact hprime
    _ = (∏ p ∈ n.primeFactors, if p < 2 ^ k then k ^ k else 1) *
        (∏ p ∈ n.primeFactors, p ^ n.factorization p) := Finset.prod_mul_distrib
    _ ≤ ((k ^ k) ^ (2 ^ k)) * n := by
      rw [hfactor]
      exact Nat.mul_le_mul_right n hsmall_prod

/-- For every `η > 0`, the number of divisors is `O(n^η)`, uniformly for all
natural numbers.  The `max` makes the zero case explicit and harmless. -/
theorem divisor_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (n.divisors.card : ℝ) ≤ C * (max 1 (n : ℝ)) ^ η := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hη
  let k : ℕ := j + 1
  have hk : 0 < k := by simp [k]
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkRone : 1 ≤ (k : ℝ) := by
    have hkone : 1 ≤ k := by omega
    exact_mod_cast hkone
  have hinv : (k : ℝ)⁻¹ ≤ η := by
    simpa [k, one_div] using hj.le
  let A : ℕ := (k ^ k) ^ (2 ^ k)
  have hA : 1 ≤ A := by
    dsimp [A]
    exact Nat.one_le_pow _ _ (pow_pos hk _)
  have hAR : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  refine ⟨(A : ℝ), lt_of_lt_of_le zero_lt_one hAR, ?_⟩
  intro n
  have hx : 1 ≤ max 1 (n : ℝ) := le_max_left _ _
  have hx0 : 0 ≤ max 1 (n : ℝ) := le_trans zero_le_one hx
  have hpow : (n.divisors.card : ℝ) ^ k ≤ (A : ℝ) * max 1 (n : ℝ) := by
    have hnat : (n.divisors.card : ℝ) ^ k ≤ (A : ℝ) * (n : ℝ) := by
      exact_mod_cast (divisors_card_pow_le k n hk)
    exact hnat.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have hroot : (n.divisors.card : ℝ) ≤
      ((A : ℝ) * max 1 (n : ℝ)) ^ ((k : ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hkR).2
    simpa only [Real.rpow_natCast] using hpow
  calc
    (n.divisors.card : ℝ) ≤ ((A : ℝ) * max 1 (n : ℝ)) ^ ((k : ℝ)⁻¹) := hroot
    _ = (A : ℝ) ^ ((k : ℝ)⁻¹) * (max 1 (n : ℝ)) ^ ((k : ℝ)⁻¹) :=
      Real.mul_rpow (by positivity) hx0
    _ ≤ (A : ℝ) * (max 1 (n : ℝ)) ^ η := by
      apply mul_le_mul
      · simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hAR (inv_le_one_of_one_le₀ hkRone))
      · exact Real.rpow_le_rpow_of_exponent_le hx hinv
      · exact Real.rpow_nonneg hx0 _
      · positivity

/-- A uniform bound on the whole range `m ≤ H^r`; in particular, take
`r = 4` for the range needed in applications.  The `max` also covers `H = 0`. -/
theorem divisor_bound_on_powers (η : ℝ) (hη : 0 < η) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H m : ℕ, m ≤ H ^ r →
      (m.divisors.card : ℝ) ≤ C * (max 1 (H : ℝ)) ^ ((r : ℝ) * η) := by
  obtain ⟨C, hC, hbound⟩ := divisor_bound η hη
  refine ⟨C, hC, ?_⟩
  intro H m hm
  have hH : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hM : (1 : ℝ) ≤ max 1 (H : ℝ) := le_max_left _ _
  have hM0 : (0 : ℝ) ≤ max 1 (H : ℝ) := le_trans zero_le_one hM
  have hmR : (m : ℝ) ≤ (H : ℝ) ^ r := by exact_mod_cast hm
  have hHle : (H : ℝ) ≤ max 1 (H : ℝ) := le_max_right _ _
  have hmax : max 1 (m : ℝ) ≤ (max 1 (H : ℝ)) ^ r := by
    exact max_le (one_le_pow₀ hM) (hmR.trans (pow_le_pow_left₀ hH hHle r))
  have hre := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ max 1 (m : ℝ)) hmax hη.le
  calc
    (m.divisors.card : ℝ) ≤ C * (max 1 (m : ℝ)) ^ η := hbound m
    _ ≤ C * (((max 1 (H : ℝ)) ^ r) ^ η) := mul_le_mul_of_nonneg_left hre hC.le
    _ = C * (max 1 (H : ℝ)) ^ ((r : ℝ) * η) := by rw [Real.rpow_natCast_mul hM0]

/-- In particular, the divisor count is uniformly subpower in `H` for every
`m ≤ H^4`.  The exponent here is the requested exponent in `H`, not four times it. -/
theorem divisor_bound_up_to_fourth_power (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ H m : ℕ, m ≤ H ^ 4 →
      (m.divisors.card : ℝ) ≤ C * (max 1 (H : ℝ)) ^ η := by
  obtain ⟨C, hC, h⟩ := divisor_bound_on_powers (η / 4) (by positivity) 4
  refine ⟨C, hC, ?_⟩
  intro H m hm
  have he : (4 : ℝ) * (η / 4) = η := by ring
  simpa only [Nat.cast_ofNat, he] using h H m hm


end DivisorSubpower

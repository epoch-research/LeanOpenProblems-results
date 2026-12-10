import Submission.ProgressionCore
import Mathlib.Data.Nat.Factorization.Root

/-!
# Positive power cores for primitive arithmetic progressions

This is a supporting finite-coefficient reduction, not an impossibility result.
The root used here is the valuation root: its prime exponents are divided by `l`.
-/

set_option autoImplicit false

namespace Erdos672

open scoped BigOperators

/-- Common divisors of primitive progression terms divide their index difference. -/
theorem powercore_ap_gcd_dvd_difference {n d i j : ℕ} (hc : n.Coprime d) :
    (n + i * d).gcd (n + j * d) ∣ j - i := by
  have hcop : ((n + i * d).gcd (n + j * d)).Coprime d :=
    Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left _ _)
      ((Nat.coprime_add_mul_right_left n d i).mpr hc)
  apply hcop.dvd_mul_right.mp
  have hd := Nat.dvd_sub (Nat.gcd_dvd_right (n + i * d) (n + j * d))
    (Nat.gcd_dvd_left (n + i * d) (n + j * d))
  simpa only [Nat.add_sub_add_left, ← Nat.sub_mul] using hd

/-- A divisor at least the block length can divide at most one term. -/
theorem powercore_large_prime_unique {n d k p i j : ℕ} (hc : n.Coprime d)
    (hk : k ≤ p) (hi : i < k) (hj : j < k)
    (hpi : p ∣ n + i * d) (hpj : p ∣ n + j * d) : i = j := by
  have hji : p ∣ j - i :=
    (Nat.dvd_gcd hpi hpj).trans (powercore_ap_gcd_dvd_difference hc)
  have hij : p ∣ i - j :=
    (Nat.dvd_gcd hpj hpi).trans (powercore_ap_gcd_dvd_difference hc)
  have hzji : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hji (by omega)
  have hzij : i - j = 0 := Nat.eq_zero_of_dvd_of_lt hij (by omega)
  omega

/-- Each individual term has valuation divisible by `l` outside the small primes. -/
theorem powercore_large_prime_valuation {n d k q l p i : ℕ} (hn : 0 < n)
    (hc : n.Coprime d) (hk : k ≤ p) (hi : i < k)
    (h : (∏ j ∈ Finset.range k, (n + j * d)) = q ^ l) :
    l ∣ (n + i * d).factorization p := by
  by_cases hpi : p ∣ n + i * d
  · have hval : (∏ j ∈ Finset.range k, (n + j * d)).factorization p =
        (n + i * d).factorization p := by
      rw [Nat.factorization_prod_apply (by
        intro j hj
        exact (Nat.add_pos_left hn _).ne')]
      apply Finset.sum_eq_single i
      · intro j hj hji
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hpj
        exact hji (powercore_large_prime_unique hc hk (Finset.mem_range.mp hj) hi hpj hpi)
      · intro hnot
        exact (hnot (Finset.mem_range.mpr hi)).elim
    rw [← hval, h]
    simp [Nat.factorization_pow, Finsupp.smul_apply]
  · simp [Nat.factorization_eq_zero_of_not_dvd hpi]

/-- The coefficient remaining after removing the maximal `l`-th power divisor. -/
def powercore_coeff (l m : ℕ) : ℕ := m / (Nat.floorRoot l m) ^ l

/-- The coefficient has exactly the factorization residues, including at nonprimes. -/
theorem powercore_factorization (l m p : ℕ) :
    (powercore_coeff l m).factorization p = m.factorization p % l := by
  unfold powercore_coeff
  rw [Nat.factorization_div Nat.floorRoot_pow_dvd]
  simp only [Finsupp.tsub_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul, Nat.factorization_floorRoot, Finsupp.floorDiv_apply, Nat.floorDiv_eq_div]
  exact (Nat.mod_def _ _).symm

/-- The coefficient and root of a positive integer are positive and reconstruct it. -/
theorem powercore_decomposition {l m : ℕ} (hl : 0 < l) (hm : 0 < m) :
    0 < powercore_coeff l m ∧ 0 < Nat.floorRoot l m ∧
      m = powercore_coeff l m * (Nat.floorRoot l m) ^ l := by
  have hb : 0 < Nat.floorRoot l m :=
    Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨hl.ne', hm.ne'⟩)
  refine ⟨Nat.div_pos (Nat.le_of_dvd hm Nat.floorRoot_pow_dvd) (pow_pos hb _), hb, ?_⟩
  exact (Nat.div_mul_cancel Nat.floorRoot_pow_dvd).symm

/-- All coefficient exponents are strictly below the positive exponent `l`. -/
theorem powercore_factorization_lt {l m : ℕ} (hl : 0 < l) (p : ℕ) :
    (powercore_coeff l m).factorization p < l := by
  rw [powercore_factorization]
  exact Nat.mod_lt _ hl

/-- All prime divisors of the coefficient of a progression term are below `k`. -/
theorem powercore_prime_support {n d k q l i p : ℕ} (hn : 0 < n)
    (hc : n.Coprime d) (hl : 0 < l)
    (h : (∏ j ∈ Finset.range k, (n + j * d)) = q ^ l) (hi : i < k)
    (hp : p.Prime) (hpa : p ∣ powercore_coeff l (n + i * d)) : p < k := by
  by_contra hpk
  have hz : (powercore_coeff l (n + i * d)).factorization p = 0 := by
    rw [powercore_factorization]
    exact Nat.mod_eq_zero_of_dvd
      (powercore_large_prime_valuation hn hc (by omega) hi h)
  have ha := (powercore_decomposition hl (Nat.add_pos_left hn (i * d))).1
  have hpos := hp.factorization_pos_of_dvd ha.ne' hpa
  omega

/-- Bounded support and bounded exponents give an explicit factorial-power divisor. -/
theorem powercore_dvd_factorial {a k l : ℕ} (ha : 0 < a)
    (hs : ∀ p : ℕ, p.Prime → p ∣ a → p < k)
    (he : ∀ p : ℕ, a.factorization p < l) :
    a ∣ ((k - 1).factorial) ^ (l - 1) := by
  apply (Nat.factorization_prime_le_iff_dvd ha.ne'
    (pow_ne_zero _ (Nat.factorial_ne_zero _))).mp
  intro p hp
  by_cases hpa : p ∣ a
  · have hpk : p ≤ k - 1 := by have := hs p hp hpa; omega
    have hf : 1 ≤ (k - 1).factorial.factorization p :=
      hp.factorization_pos_of_dvd (Nat.factorial_ne_zero _)
        (Nat.dvd_factorial hp.pos hpk)
    have he' : a.factorization p ≤ l - 1 := by have := he p; omega
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact he'.trans (by simpa using Nat.mul_le_mul_left (l - 1) hf)
  · simp [Nat.factorization_eq_zero_of_not_dvd hpa]

/-- Positive coefficient extraction for each term, with exact valuations and a finite bound. -/
theorem powercore_extract_term {n d k q l i : ℕ} (hn : 0 < n)
    (hc : n.Coprime d) (hl : 0 < l)
    (h : (∏ j ∈ Finset.range k, (n + j * d)) = q ^ l) (hi : i < k) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n + i * d = a * b ^ l ∧
      (∀ p : ℕ, p.Prime → p ∣ a → p < k) ∧
      (∀ p : ℕ, a.factorization p = (n + i * d).factorization p % l) ∧
      (∀ p : ℕ, a.factorization p < l) ∧
      a ∣ ((k - 1).factorial) ^ (l - 1) := by
  obtain ⟨ha, hb, hm⟩ := powercore_decomposition hl (Nat.add_pos_left hn (i * d))
  have hs := fun p hp hpa => powercore_prime_support hn hc hl h hi (p := p) hp hpa
  have he := powercore_factorization_lt (m := n + i * d) hl
  exact ⟨powercore_coeff l (n + i * d), Nat.floorRoot l (n + i * d),
    ha, hb, hm, hs, powercore_factorization l (n + i * d), he,
    powercore_dvd_factorial ha hs he⟩

/-- Simultaneous extraction with coefficients in an explicit finite set depending only on `k,l`.
No assertion that this finite set of coefficient patterns is impossible is made. -/
theorem powercore_finite_reduction {n d k q l : ℕ} (hn : 0 < n)
    (hc : n.Coprime d) (hl : 0 < l)
    (h : (∏ j ∈ Finset.range k, (n + j * d)) = q ^ l) :
    ∃ a b : Fin k → ℕ, ∀ i : Fin k,
      0 < a i ∧ 0 < b i ∧ n + i.val * d = a i * (b i) ^ l ∧
      (∀ p : ℕ, p.Prime → p ∣ a i → p < k) ∧
      (∀ p : ℕ, (a i).factorization p = (n + i.val * d).factorization p % l) ∧
      (∀ p : ℕ, (a i).factorization p < l) ∧
      a i ∈ (((k - 1).factorial) ^ (l - 1)).divisors := by
  classical
  choose a b hab using fun i : Fin k => powercore_extract_term hn hc hl h i.isLt
  refine ⟨a, b, fun i => ?_⟩
  obtain ⟨ha, hb, hm, hs, hv, he, hd⟩ := hab i
  exact ⟨ha, hb, hm, hs, hv, he,
    Nat.mem_divisors.mpr ⟨hd, pow_ne_zero _ (Nat.factorial_ne_zero _)⟩⟩

/-- Removing the maximal power from every factor preserves the condition that
its product is an `l`-th power. The witnesses here are natural numbers. -/
theorem powercore_product_is_power {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {l q : ℕ} (hl : 0 < l) (hf : ∀ i ∈ s, 0 < f i)
    (h : (∏ i ∈ s, f i) = q ^ l) :
    ∃ r : ℕ, (∏ i ∈ s, powercore_coeff l (f i)) = r ^ l := by
  let A := ∏ i ∈ s, powercore_coeff l (f i)
  let B := ∏ i ∈ s, Nat.floorRoot l (f i)
  have hB : 0 < B := Finset.prod_pos fun i hi => (powercore_decomposition hl (hf i hi)).2.1
  have hab : A * B ^ l = q ^ l := by
    calc
      A * B ^ l = ∏ i ∈ s, powercore_coeff l (f i) * (Nat.floorRoot l (f i)) ^ l := by
        simp only [A, B, Finset.prod_mul_distrib, Finset.prod_pow]
      _ = ∏ i ∈ s, f i := by
        apply Finset.prod_congr rfl
        intro i hi
        exact (powercore_decomposition hl (hf i hi)).2.2.symm
      _ = q ^ l := h
  have hdvd : B ∣ q := (Nat.pow_dvd_pow_iff hl.ne').mp
    ⟨A, by simpa only [mul_comm] using hab.symm⟩
  obtain ⟨r, hr⟩ := hdvd
  refine ⟨r, ?_⟩
  rw [hr, mul_pow] at hab
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hB l) (by simpa only [mul_comm] using hab)

/-- The coefficient product cannot be one for an even exponent on a positive
progression of length at least four: that would make every term a square. -/
theorem powercore_product_ne_one_of_even {k n d l : ℕ}
    (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d) (hl : 0 < l) (he : Even l) :
    (∏ i ∈ Finset.range k, powercore_coeff l (n + i * d)) ≠ 1 := by
  intro h
  have hterms := Finset.prod_eq_one_iff.mp h
  have hfour : IsSquare (∏ i ∈ Finset.range 4, (n + i * d)) := by
    apply Finset.isSquare_prod
    intro i hi
    have hik : i ∈ Finset.range k :=
      Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hk)
    have hm := (powercore_decomposition hl (Nat.add_pos_left hn (i * d))).2.2
    rw [hterms i hik, one_mul] at hm
    rw [hm]
    exact he.isSquare_pow _
  apply APFourSquares.not_isSquare_four_ap hn hd
  simpa [Finset.prod_range_succ, mul_assoc] using hfour

end Erdos672

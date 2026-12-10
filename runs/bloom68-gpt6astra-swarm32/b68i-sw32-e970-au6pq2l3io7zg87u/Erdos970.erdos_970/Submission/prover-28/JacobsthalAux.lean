import FormalConjecturesUtil

/-!
# An exponential uniform Jacobsthal bound

This file proves an exponential bound for coprime points in integer intervals,
independently of either target declaration in `Submission.Spec`.

A sum of `m` geometric sequences that vanishes at its first `m` inputs vanishes
everywhere.  This follows by applying the difference operator
`f(t) ↦ f(t+1) - λ * f(t)` to eliminate one summand, and does not require distinct
frequencies.  Expanding a product of `r` factors `1 - ζₚ^(a+t)` gives `2^r`
geometric sequences.  A point congruent to `1` modulo `n` shows that this product
is not identically zero.

This exponential bound is auxiliary infrastructure, not a quadratic bound.
-/

namespace Erdos970

open Finset

/-- An exponential sum with `s.card` terms is determined by its first `s.card`
values, even when some of its frequencies coincide. -/
theorem exponential_sum_eq_zero_of_initial_eq_zero
    {ι R : Type*} [CommRing R] (s : Finset ι) (c z : ι → R)
    (h : ∀ t : ℕ, t < s.card → ∑ i ∈ s, c i * z i ^ t = 0) :
    ∀ t : ℕ, ∑ i ∈ s, c i * z i ^ t = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j s hj ih =>
    have hdiff (t : ℕ) :
        (∑ i ∈ insert j s, c i * z i ^ (t + 1)) -
            z j * (∑ i ∈ insert j s, c i * z i ^ t) =
          ∑ i ∈ s, (c i * (z i - z j)) * z i ^ t := by
      simp only [Finset.sum_insert hj, pow_succ, mul_add, Finset.mul_sum]
      have he : c j * (z j ^ t * z j) = z j * (c j * z j ^ t) := by ring
      rw [he, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ ↦ by ring)
    have hd : ∀ t : ℕ, ∑ i ∈ s, (c i * (z i - z j)) * z i ^ t = 0 := by
      apply ih
      intro t ht
      rw [← hdiff]
      have ht0 : t < (insert j s).card := by
        rw [Finset.card_insert_of_notMem hj]
        omega
      have ht1 : t + 1 < (insert j s).card := by
        rw [Finset.card_insert_of_notMem hj]
        omega
      rw [h t ht0, h (t + 1) ht1, mul_zero, sub_zero]
    intro t
    induction t with
    | zero =>
      exact h 0 (by rw [Finset.card_insert_of_notMem hj]; omega)
    | succ t ht =>
      have he := hdiff t
      rw [hd t, ht, mul_zero, sub_zero] at he
      exact he

/-- Expanding the product gives at most `2 ^ s.card` geometric sequences. -/
theorem prod_one_sub_zpow_eq_sum
    {ι : Type*} (s : Finset ι) (z : ι → ℂ) (hz : ∀ i, z i ≠ 0)
    (a : ℤ) (t : ℕ) :
    (∏ i ∈ s, (1 - z i ^ (a + (t : ℤ)))) =
      ∑ u ∈ s.powerset, (∏ i ∈ u, -(z i ^ a)) * (∏ i ∈ u, z i) ^ t := by
  classical
  simp_rw [zpow_add₀ (hz _), zpow_natCast, sub_eq_add_neg, ← neg_mul,
    Finset.prod_one_add, Finset.prod_mul_distrib, Finset.prod_pow]

/-- If such a product is nonzero somewhere, it is nonzero among its first
`2 ^ s.card` values. -/
theorem exists_lt_two_pow_card_prod_ne_zero
    {ι : Type*} (s : Finset ι) (z : ι → ℂ) (hz : ∀ i, z i ≠ 0)
    (a : ℤ)
    (h : ∃ t : ℕ, (∏ i ∈ s, (1 - z i ^ (a + (t : ℤ)))) ≠ 0) :
    ∃ t : ℕ, t < 2 ^ s.card ∧
      (∏ i ∈ s, (1 - z i ^ (a + (t : ℤ)))) ≠ 0 := by
  classical
  by_contra hnot
  push Not at hnot
  have hsum : ∀ t : ℕ, ∑ u ∈ s.powerset,
      (∏ i ∈ u, -(z i ^ a)) * (∏ i ∈ u, z i) ^ t = 0 := by
    apply exponential_sum_eq_zero_of_initial_eq_zero
    intro t ht
    rw [← prod_one_sub_zpow_eq_sum s z hz a t]
    exact hnot t (by simpa only [Finset.card_powerset] using ht)
  obtain ⟨t, ht⟩ := h
  apply ht
  rw [prod_one_sub_zpow_eq_sum s z hz a t]
  exact hsum t

/-- An interval of `2 ^ n.primeFactors.card` consecutive integers contains an
integer coprime to the positive integer `n`. -/
theorem exists_coprime_two_pow_interval (n : ℕ) (hn : 0 < n) (a : ℤ) :
    ∃ i : ℕ, i < 2 ^ n.primeFactors.card ∧ (a + i).natAbs.Coprime n := by
  classical
  let z : ℕ → ℂ := fun p ↦ Complex.exp (2 * Real.pi * Complex.I / p)
  have hz (p : ℕ) : z p ≠ 0 := Complex.exp_ne_zero _
  have hprim (p : ℕ) (hp : p ∈ n.primeFactors) : IsPrimitiveRoot (z p) p :=
    Complex.isPrimitiveRoot_exp p (Nat.prime_of_mem_primeFactors hp).ne_zero
  let b : ℕ := ((1 - a) % (n : ℤ)).toNat
  have hbcast : (b : ℤ) = (1 - a) % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have hnb : (n : ℤ) ∣ a + (b : ℤ) - 1 := by
    refine ⟨-((1 - a) / (n : ℤ)), ?_⟩
    rw [hbcast]
    have h := Int.emod_add_mul_ediv (1 - a) (n : ℤ)
    nlinarith
  have hb : (∏ p ∈ n.primeFactors, (1 - z p ^ (a + (b : ℤ)))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp he
    have hpb : (p : ℤ) ∣ a + (b : ℤ) :=
      ((hprim p hp).zpow_eq_one_iff_dvd _).mp (sub_eq_zero.mp he).symm
    have hpn : (p : ℤ) ∣ (n : ℤ) := by
      exact_mod_cast Nat.dvd_of_mem_primeFactors hp
    have hp1 : (p : ℤ) ∣ 1 := by
      simpa using dvd_sub hpb (hpn.trans hnb)
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one (by exact_mod_cast hp1)
  obtain ⟨i, hi, hprod⟩ :=
    exists_lt_two_pow_card_prod_ne_zero n.primeFactors z hz a ⟨b, hb⟩
  refine ⟨i, hi, ?_⟩
  by_contra hnot
  obtain ⟨p, hp, hpa, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hpmem : p ∈ n.primeFactors := hp.mem_primeFactors hpn hn.ne'
  have he : z p ^ (a + (i : ℤ)) = 1 :=
    ((hprim p hpmem).zpow_eq_one_iff_dvd _).mpr (Int.natCast_dvd.mpr hpa)
  apply hprod
  exact Finset.prod_eq_zero_iff.mpr ⟨p, hpmem, by rw [he, sub_self]⟩

/-- A coprime point always occurs weakly to the left of a given integer. -/
theorem exists_coprime_backward_offset (n : ℕ) (hn : 0 < n) (a : ℤ) :
    ∃ j : ℕ, (a - (j : ℤ)).natAbs.Coprime n := by
  let j : ℕ := ((a - 1) % (n : ℤ)).toNat
  have hj : (j : ℤ) = (a - 1) % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have he : a - (j : ℤ) = 1 + (n : ℤ) * ((a - 1) / (n : ℤ)) := by
    rw [hj]
    have h := Int.emod_add_mul_ediv (a - 1) (n : ℤ)
    nlinarith
  refine ⟨j, ?_⟩
  have hg : Int.gcd (a - (j : ℤ)) (n : ℤ) = 1 := by
    rw [he, Int.gcd_add_mul_left_left]
    simp
  simpa [Int.gcd_eq_natAbs, Nat.Coprime] using hg

end Erdos970

import Mathlib

/-!
Exact arithmetic for the cubic rough-core `2 * Omega` identity when the
rough part has at most two prime factors with multiplicity.  This does not
assert a polynomial large-square estimate or any summatory asymptotic.
-/

namespace Erdos975CubicRoughSquare975

open scoped ArithmeticFunction.Omega
open ArithmeticFunction

/-- The divisor count of a prime power. -/
theorem card_divisors_prime_power (p k : ℕ) (hp : p.Prime) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp]
  simp

/-- A natural number with exactly two prime factors, counting multiplicity,
is the product of two (not necessarily distinct) primes. -/
theorem two_factors (r : ℕ) (hr : r ≠ 0) (h : Ω r = 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = p * q := by
  have hl : r.primeFactorsList.length = 2 := by
    simpa only [cardFactors_apply] using h
  obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp hl
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
  have hprod := Nat.prod_primeFactorsList hr
  rw [hpq] at hprod
  refine ⟨p, q, hp, hq, ?_⟩
  simpa using hprod.symm

/-- A product of distinct primes is not the square of a prime. -/
theorem distinct_primes_not_prime_square (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ ∃ s : ℕ, s.Prime ∧ p * q = s ^ 2 := by
  rintro ⟨s, hs, h⟩
  have hspq : s ∣ p * q := by rw [h]; exact dvd_pow_self s (by norm_num)
  rcases hs.dvd_mul.mp hspq with hsp | hsq
  · have heq : p = s := (hp.dvd_iff_eq hs.ne_one).mp hsp
    subst s
    have hmul : p * q = p * p := by simpa [pow_two] using h
    have hp0 : 0 < p := hp.pos
    have : q = p := Nat.eq_of_mul_eq_mul_left hp0 hmul
    exact hne this.symm
  · have heq : q = s := (hq.dvd_iff_eq hs.ne_one).mp hsq
    subst s
    have hmul : q * p = q * q := by simpa [pow_two, mul_comm] using h
    have hq0 : 0 < q := hq.pos
    have : p = q := Nat.eq_of_mul_eq_mul_left hq0 hmul
    exact hne this

open Classical in
/-- Exact `2k` table including both the unit and prime-square corrections. -/
theorem rough_two_k (r : ℕ) (hr : r ≠ 0) (h : Ω r ≤ 2) :
    (r.divisors.card : ℤ) + (if ∃ p : ℕ, p.Prime ∧ r = p ^ 2 then 1 else 0) =
      2 * (Ω r : ℤ) + (if r = 1 then 1 else 0) := by
  have hcases : Ω r = 0 ∨ Ω r = 1 ∨ Ω r = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hr1 : r = 1 := (cardFactors_eq_zero_iff_eq_zero_or_one.mp h0).resolve_left hr
    have hsq : ¬ ∃ p : ℕ, p.Prime ∧ r = p ^ 2 := by
      rintro ⟨p, hp, heq⟩
      rw [hr1] at heq
      have hp2 := hp.two_le
      nlinarith [sq_nonneg (p : ℤ)]
    rw [if_neg hsq, if_pos hr1]
    simp [hr1]
  · have hp : r.Prime := cardFactors_eq_one_iff_prime.mp h1
    have hr1 : r ≠ 1 := hp.ne_one
    have hsq : ¬ ∃ p : ℕ, p.Prime ∧ r = p ^ 2 := by
      rintro ⟨p, hprime, heq⟩
      have hc : Ω (p ^ 2) = 2 := cardFactors_apply_prime_pow hprime
      rw [← heq, h1] at hc
      norm_num at hc
    have hcard : r.divisors.card = 2 := by
      simpa using card_divisors_prime_power r 1 hp
    simp [hcard, h1, hr1, hsq]
  · obtain ⟨p, q, hp, hq, rfl⟩ := two_factors r hr h2
    have hr1 : p * q ≠ 1 := by
      intro heq
      have : Ω (p * q) = 0 := by simp [heq]
      omega
    by_cases heq : p = q
    · subst q
      have hsq : ∃ s : ℕ, s.Prime ∧ p * p = s ^ 2 := ⟨p, hp, by ring⟩
      have hcard : (p * p).divisors.card = 3 := by
        simpa [pow_two] using card_divisors_prime_power p 2 hp
      simp [hcard, h2, hr1, hsq]
    · have hsq := distinct_primes_not_prime_square p q hp hq heq
      have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr heq
      have hp2 : p.divisors.card = 2 := by
        simpa using card_divisors_prime_power p 1 hp
      have hq2 : q.divisors.card = 2 := by
        simpa using card_divisors_prime_power q 1 hq
      have hcard : (p * q).divisors.card = 4 := by
        rw [hcop.card_divisors_mul, hp2, hq2]
      simp [hcard, h2, hr1, hsq]

open Classical in
/-- The same identity after multiplying by an arbitrary coprime smooth part. -/
theorem weighted_rough_two_k (a r : ℕ) (hr : r ≠ 0) (h : Ω r ≤ 2)
    (hc : a.Coprime r) :
    ((a * r).divisors.card : ℤ) +
      (if ∃ p : ℕ, p.Prime ∧ r = p ^ 2 then (a.divisors.card : ℤ) else 0) =
      2 * (Ω r : ℤ) * (a.divisors.card : ℤ) +
        (if r = 1 then (a.divisors.card : ℤ) else 0) := by
  have ht := rough_two_k r hr h
  rw [hc.card_divisors_mul]
  push_cast
  split_ifs at ht ⊢ <;> simp_all <;> nlinarith

#print axioms card_divisors_prime_power
#print axioms two_factors
#print axioms distinct_primes_not_prime_square
#print axioms rough_two_k
#print axioms weighted_rough_two_k

end Erdos975CubicRoughSquare975

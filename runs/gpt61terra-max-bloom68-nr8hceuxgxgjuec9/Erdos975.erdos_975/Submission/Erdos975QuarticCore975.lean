import Submission.Erdos975CubicRoughSquare975

/-!
Finite prime-factor cases for the quartic rough core.  These lemmas contain
no analytic estimate and do not import the specification.
-/

namespace Erdos975QuarticCore975

open scoped ArithmeticFunction.Omega
open ArithmeticFunction
open Erdos975CubicRoughSquare975

/-- Exactly three prime factors, counted with multiplicity, admit a
three-prime factorization. -/
theorem three_factors (r : ℕ) (hr : r ≠ 0) (h : Ω r = 3) :
    ∃ p q s : ℕ, p.Prime ∧ q.Prime ∧ s.Prime ∧ r = p * q * s := by
  have hl : r.primeFactorsList.length = 3 := by
    simpa only [cardFactors_apply] using h
  obtain ⟨p, q, s, hpqs⟩ := List.length_eq_three.mp hl
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpqs]; simp)
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpqs]; simp)
  have hs : s.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpqs]; simp)
  have hprod := Nat.prod_primeFactorsList hr
  rw [hpqs] at hprod
  refine ⟨p, q, s, hp, hq, hs, ?_⟩
  simpa [mul_assoc] using hprod.symm

/-- The three-factor possibilities are a cube, a square times a different
prime, or the product of three distinct primes. -/
theorem three_factor_shapes (r : ℕ) (hr : r ≠ 0) (h : Ω r = 3) :
    (∃ p : ℕ, p.Prime ∧ r = p ^ 3) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ r = p ^ 2 * q) ∨
    (∃ p q s : ℕ, p.Prime ∧ q.Prime ∧ s.Prime ∧
      p ≠ q ∧ p ≠ s ∧ q ≠ s ∧ r = p * q * s) := by
  obtain ⟨p, q, s, hp, hq, hs, hr⟩ := three_factors r hr h
  by_cases hpq : p = q
  · by_cases hps : p = s
    · left
      refine ⟨p, hp, ?_⟩
      rw [hr, ← hpq, ← hps]
      ring
    · right; left
      refine ⟨p, s, hp, hs, hps, ?_⟩
      rw [hr, ← hpq]
      ring
  · by_cases hps : p = s
    · right; left
      refine ⟨p, q, hp, hq, hpq, ?_⟩
      rw [hr, ← hps]
      ring
    · by_cases hqs : q = s
      · right; left
        refine ⟨q, p, hq, hp, Ne.symm hpq, ?_⟩
        rw [hr, ← hqs]
        ring
      · right; right
        exact ⟨p, q, s, hp, hq, hs, hpq, hps, hqs, hr⟩

/-- A prime cube has four divisors. -/
theorem divisors_prime_cube (p : ℕ) (hp : p.Prime) : (p ^ 3).divisors.card = 4 := by
  simpa using card_divisors_prime_power p 3 hp

/-- A square of one prime times a different prime has six divisors. -/
theorem divisors_prime_square_mul_prime (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : (p ^ 2 * q).divisors.card = 6 := by
  have hc : (p ^ 2).Coprime q := ((Nat.coprime_primes hp hq).2 hne).pow_left 2
  have h1 : (p ^ 2).divisors.card = 3 := by
    simpa using card_divisors_prime_power p 2 hp
  have h2 : q.divisors.card = 2 := by
    simpa using card_divisors_prime_power q 1 hq
  rw [hc.card_divisors_mul, h1, h2]

/-- Three distinct primes have eight divisors. -/
theorem divisors_three_distinct_primes (p q s : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hs : s.Prime) (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) :
    (p * q * s).divisors.card = 8 := by
  have hpq' : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have hps' : p.Coprime s := (Nat.coprime_primes hp hs).2 hps
  have hqs' : q.Coprime s := (Nat.coprime_primes hq hs).2 hqs
  have hc : (p * q).Coprime s := hps'.mul_left hqs'
  have h1 : p.divisors.card = 2 := by simpa using card_divisors_prime_power p 1 hp
  have h2 : q.divisors.card = 2 := by simpa using card_divisors_prime_power q 1 hq
  have h3 : s.divisors.card = 2 := by simpa using card_divisors_prime_power s 1 hs
  rw [hc.card_divisors_mul, hpq'.card_divisors_mul, h1, h2, h3]

/-- A prime square times a different prime is not a prime cube. -/
theorem square_mul_prime_not_prime_cube (p q : ℕ) (hp : p.Prime)
    (hne : p ≠ q) : ¬ ∃ s : ℕ, s.Prime ∧ p ^ 2 * q = s ^ 3 := by
  rintro ⟨s, hs, heq⟩
  have hp_dvd : p ∣ p ^ 2 * q := by
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by norm_num)) q
  have hp_dvd_s : p ∣ s := hp.dvd_of_dvd_pow (heq ▸ hp_dvd)
  have hps : p = s := (Nat.prime_dvd_prime_iff_eq hp hs).mp hp_dvd_s
  subst s
  have hm : (p ^ 2) * q = (p ^ 2) * p := by
    simpa [pow_succ] using heq
  have hqp : q = p := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hm
  exact hne hqp.symm

/-- A product of three pairwise distinct primes is squarefree. -/
theorem squarefree_three_distinct_primes (p q s : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hs : s.Prime) (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) :
    Squarefree (p * q * s) := by
  have hpq' : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have hps' : p.Coprime s := (Nat.coprime_primes hp hs).2 hps
  have hqs' : q.Coprime s := (Nat.coprime_primes hq hs).2 hqs
  have hc : (p * q).Coprime s := hps'.mul_left hqs'
  exact (Nat.squarefree_mul hc).2 ⟨(Nat.squarefree_mul hpq').2 ⟨hp.squarefree, hq.squarefree⟩,
    hs.squarefree⟩

/-- Prime squares dividing a natural number prevent it from being squarefree. -/
theorem not_squarefree_of_prime_square_dvd (p r : ℕ) (hp : p.Prime)
    (hd : p ^ 2 ∣ r) : ¬ Squarefree r := by
  intro h
  have hn := (Nat.squarefree_iff_prime_squarefree.mp h) p hp
  apply hn
  simpa [pow_two] using hd

open Classical in
/-- Complete exact quartic `2*Omega` table, with the prime-square, prime-cube,
unit, and squarefree three-prime corrections. -/
theorem rough_three_k (r : ℕ) (hr : r ≠ 0) (h : Ω r ≤ 3) :
    (r.divisors.card : ℤ) +
      (if ∃ p : ℕ, p.Prime ∧ r = p ^ 2 then 1 else 0) +
      (if ∃ p : ℕ, p.Prime ∧ r = p ^ 3 then 2 else 0) =
      2 * (Ω r : ℤ) + (if r = 1 then 1 else 0) +
      (if Ω r = 3 ∧ Squarefree r then 2 else 0) := by
  by_cases h2 : Ω r ≤ 2
  · have hc : ¬ ∃ p : ℕ, p.Prime ∧ r = p ^ 3 := by
      rintro ⟨p, hp, heq⟩
      rw [heq, cardFactors_apply_prime_pow hp] at h2
      omega
    have ht : ¬ (Ω r = 3 ∧ Squarefree r) := by omega
    simpa [hc, ht] using rough_two_k r hr h2
  · have h3 : Ω r = 3 := by omega
    have hsq : ¬ ∃ p : ℕ, p.Prime ∧ r = p ^ 2 := by
      rintro ⟨p, hp, heq⟩
      rw [heq, cardFactors_apply_prime_pow hp] at h3
      omega
    have hr1 : r ≠ 1 := by
      intro heq
      rw [heq, cardFactors_one] at h3
      omega
    rcases three_factor_shapes r hr h3 with hc | hs | ht
    · obtain ⟨p, hp, heq⟩ := hc
      have hnfree : ¬ Squarefree r := by
        apply not_squarefree_of_prime_square_dvd p r hp
        rw [heq, pow_succ]
        exact dvd_mul_right _ _
      have hc' : ∃ p : ℕ, p.Prime ∧ r = p ^ 3 := ⟨p, hp, heq⟩
      have hcard : r.divisors.card = 4 := by rw [heq]; exact divisors_prime_cube p hp
      simp [hsq, hc', hr1, hnfree, h3, hcard]
    · obtain ⟨p, q, hp, hq, hpq, heq⟩ := hs
      have hnfree : ¬ Squarefree r := by
        apply not_squarefree_of_prime_square_dvd p r hp
        rw [heq]
        exact dvd_mul_right _ _
      have hncube : ¬ ∃ s : ℕ, s.Prime ∧ r = s ^ 3 := by
        rw [heq]
        exact square_mul_prime_not_prime_cube p q hp hpq
      have hcard : r.divisors.card = 6 := by
        rw [heq]
        exact divisors_prime_square_mul_prime p q hp hq hpq
      simp [hsq, hncube, hr1, hnfree, h3, hcard]
    · obtain ⟨p, q, s, hp, hq, hs, hpq, hps, hqs, heq⟩ := ht
      have hfree : Squarefree r := by
        rw [heq]
        exact squarefree_three_distinct_primes p q s hp hq hs hpq hps hqs
      have hncube : ¬ ∃ v : ℕ, v.Prime ∧ r = v ^ 3 := by
        rintro ⟨v, hv, hv_eq⟩
        have hd : v ^ 2 ∣ r := by
          rw [hv_eq, pow_succ]
          exact dvd_mul_right _ _
        exact (not_squarefree_of_prime_square_dvd v r hv hd) hfree
      have hcard : r.divisors.card = 8 := by
        rw [heq]
        exact divisors_three_distinct_primes p q s hp hq hs hpq hps hqs
      simp [hsq, hncube, hr1, hfree, h3, hcard]

open Classical in
/-- The complete table after multiplication by an arbitrary coprime factor. -/
theorem weighted_rough_three_k (a r : ℕ) (hr : r ≠ 0) (h : Ω r ≤ 3)
    (hc : a.Coprime r) :
    ((a * r).divisors.card : ℤ) +
      (if ∃ p : ℕ, p.Prime ∧ r = p ^ 2 then (a.divisors.card : ℤ) else 0) +
      (if ∃ p : ℕ, p.Prime ∧ r = p ^ 3 then 2 * (a.divisors.card : ℤ) else 0) =
      2 * (Ω r : ℤ) * (a.divisors.card : ℤ) +
      (if r = 1 then (a.divisors.card : ℤ) else 0) +
      (if Ω r = 3 ∧ Squarefree r then 2 * (a.divisors.card : ℤ) else 0) := by
  have hb := congrArg (fun z : ℤ => (a.divisors.card : ℤ) * z)
    (rough_three_k r hr h)
  rw [hc.card_divisors_mul, Nat.cast_mul]
  split_ifs at hb ⊢ <;> ring_nf at hb ⊢ <;> exact hb

#print axioms three_factors
#print axioms three_factor_shapes
#print axioms divisors_prime_cube
#print axioms divisors_prime_square_mul_prime
#print axioms divisors_three_distinct_primes
#print axioms square_mul_prime_not_prime_cube
#print axioms squarefree_three_distinct_primes
#print axioms not_squarefree_of_prime_square_dvd
#print axioms rough_three_k
#print axioms weighted_rough_three_k

end Erdos975QuarticCore975

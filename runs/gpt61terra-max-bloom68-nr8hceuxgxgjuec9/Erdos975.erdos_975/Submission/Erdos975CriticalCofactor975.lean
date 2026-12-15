import Submission.Erdos975CubicRoughSquare975
import Mathlib

/-!
Elementary divisor weights used in the critical-cofactor larger-sieve
argument.  The module asserts no character-sum, sieve, polynomial estimate,
or asymptotic, and imports no declaration from the specification.
-/

namespace Erdos975CriticalCofactor975

open scoped Pointwise ArithmeticFunction.Omega ArithmeticFunction.omega
open ArithmeticFunction

/-- The ordinary divisor count is submultiplicative even when the factors
are not coprime (including the zero cases). -/
theorem divisor_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

/-- A list of primes, allowing repetitions, has divisor-count growth at
most `(k + 1)` per listed prime after taking a `k`th power. -/
theorem divisor_card_list_power_bound (k : ℕ) (l : List ℕ)
    (hp : ∀ p ∈ l, p.Prime) :
    (l.prod ^ k).divisors.card ≤ (k + 1) ^ l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
      have hprime : p.Prime := hp p (by simp)
      have htail : ∀ q ∈ l, q.Prime := by
        intro q hq
        exact hp q (by simp [hq])
      have hmul := divisor_card_mul_le (p ^ k) (l.prod ^ k)
      have hpower := Erdos975CubicRoughSquare975.card_divisors_prime_power p k hprime
      have hbound := ih htail
      simp only [List.prod_cons, List.length_cons, mul_pow, pow_succ]
      rw [hpower] at hmul
      calc
        ((p ^ k) * (l.prod ^ k)).divisors.card ≤
            (k + 1) * (l.prod ^ k).divisors.card := hmul
        _ ≤ (k + 1) * (k + 1) ^ l.length :=
            Nat.mul_le_mul_left (k + 1) hbound
        _ = (k + 1) ^ l.length * (k + 1) := Nat.mul_comm _ _

/-- The `k`th power of any nonzero integer has at most `(k+1)^Omega(b)`
positive divisors, with prime factors counted with multiplicity. -/
theorem divisor_card_pow_le (b k : ℕ) (hb : b ≠ 0) :
    (b ^ k).divisors.card ≤ (k + 1) ^ Ω b := by
  have hp : ∀ p ∈ b.primeFactorsList, p.Prime := by
    intro p h
    exact Nat.prime_of_mem_primeFactorsList h
  have h := divisor_card_list_power_bound k b.primeFactorsList hp
  rw [Nat.prod_primeFactorsList hb, ← cardFactors_apply] at h
  exact h

/-- A bound on the number of prime factors gives a uniform divisor bound
for the power, independently of the size or factorization of the base. -/
theorem divisor_card_pow_le_of_omega_le (b k J : ℕ)
    (hb : b ≠ 0) (hJ : Ω b ≤ J) :
    (b ^ k).divisors.card ≤ (k + 1) ^ J := by
  exact (divisor_card_pow_le b k hb).trans
    (Nat.pow_le_pow_right (Nat.succ_pos k) hJ)

/-- The elementary weight used when `f(n) = q * b^k`: no coprimality
between the cofactor and the power base is needed. -/
theorem cofactor_weight_bound (q b k J : ℕ)
    (hb : b ≠ 0) (hJ : Ω b ≤ J) :
    (q * b ^ k).divisors.card ≤ (k + 1) ^ J * q.divisors.card := by
  calc
    (q * b ^ k).divisors.card ≤ q.divisors.card * (b ^ k).divisors.card :=
      divisor_card_mul_le q (b ^ k)
    _ ≤ q.divisors.card * (k + 1) ^ J :=
      Nat.mul_le_mul_left _ (divisor_card_pow_le_of_omega_le b k J hb hJ)
    _ = (k + 1) ^ J * q.divisors.card := Nat.mul_comm _ _

/-- Selecting a list of prime factors with repetitions produces a base
whose total number of prime factors is exactly the list length. -/
theorem omega_prime_list_product (l : List ℕ)
    (hp : ∀ p ∈ l, p.Prime) : Ω l.prod = l.length := by
  rw [cardFactors_apply]
  exact (Nat.primeFactorsList_unique rfl hp).length_eq.symm


/-- If every relative prime factor is at least one and their weighted
product is at most `L`, then any selected relative factor with positive
exponent is at most `L`.  This is the finite mixed-boundary step. -/
theorem mixed_boundary_factor {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (r : ι → ℝ) (e : ι → ℕ) (j : ι) (L : ℝ)
    (hj : j ∈ s) (he : e j ≠ 0) (hr : ∀ i ∈ s, 1 ≤ r i)
    (hL : (∏ i ∈ s, r i ^ e i) ≤ L) : r j ≤ L := by
  have hp : r j ^ e j ≤ ∏ i ∈ s, r i ^ e i := by
    have h := Finset.prod_le_prod_of_subset_of_one_le
      (f := fun i => r i ^ e i) (Finset.singleton_subset_iff.mpr hj)
      (by
        intro i hi
        have hi' : i ∈ s := (Finset.singleton_subset_iff.mpr hj) hi
        exact le_trans (by norm_num) (one_le_pow₀ (hr i hi')))
      (by
        intro i hi hnot
        exact one_le_pow₀ (hr i hi))
    simpa using h
  exact (le_self_pow₀ (hr j hj) he).trans (hp.trans hL)


/-- The number of distinct prime factors is the cardinality of the usual
finite set of prime factors. -/
theorem distinct_factors_eq_card (n : ℕ) : ω n = n.primeFactors.card := by
  rw [cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]

/-- The number of distinct prime factors never exceeds the number counted
with multiplicity. -/
theorem distinct_factors_le_factors (n : ℕ) : ω n ≤ Ω n := by
  rw [cardDistinctFactors_apply, cardFactors_apply]
  exact n.primeFactorsList.dedup_sublist.length_le

/-- Distinct prime factors are subadditive under multiplication; equality is
not assumed when the factors share primes. -/
theorem distinct_factors_mul_le (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ω (a * b) ≤ ω a + ω b := by
  rw [distinct_factors_eq_card, distinct_factors_eq_card,
    distinct_factors_eq_card, Nat.primeFactors_mul ha hb]
  exact Finset.card_union_le _ _

/-- A positive power has the same distinct prime factors as its base. -/
theorem distinct_factors_pow (b k : ℕ) (hk : k ≠ 0) :
    ω (b ^ k) = ω b := by
  rw [distinct_factors_eq_card, distinct_factors_eq_card,
    Nat.primeFactors_pow b hk]

/-- If a positive `k`th power divides a nonzero integer, the excess of
prime-factor multiplicity over distinct-prime count is at least
`(k-1) * Omega(base)`.  This permits overlapping prime factors in the
cofactor and the base. -/
theorem repeated_excess_of_power_dvd (m b k : ℕ) (hm : m ≠ 0)
    (hk : 0 < k) (hdiv : b ^ k ∣ m) :
    (k - 1) * Ω b ≤ Ω m - ω m := by
  obtain ⟨q, rfl⟩ := hdiv
  have hpow : b ^ k ≠ 0 := by
    intro hzero
    apply hm
    simp [hzero]
  have hq : q ≠ 0 := by
    intro hzero
    apply hm
    simp [hzero]
  have hOmega : Ω (b ^ k * q) = k * Ω b + Ω q := by
    rw [cardFactors_mul hpow hq, cardFactors_pow]
  have homega := distinct_factors_mul_le (b ^ k) q hpow hq
  rw [distinct_factors_pow b k (by omega)] at homega
  have hb := distinct_factors_le_factors b
  have hq' := distinct_factors_le_factors q
  have hsplit : k * Ω b = (k - 1) * Ω b + Ω b := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    ring
  omega

#print axioms divisor_card_mul_le
#print axioms divisor_card_list_power_bound
#print axioms divisor_card_pow_le
#print axioms divisor_card_pow_le_of_omega_le
#print axioms cofactor_weight_bound
#print axioms omega_prime_list_product
#print axioms mixed_boundary_factor
#print axioms distinct_factors_eq_card
#print axioms distinct_factors_le_factors
#print axioms distinct_factors_mul_le
#print axioms distinct_factors_pow
#print axioms repeated_excess_of_power_dvd

end Erdos975CriticalCofactor975

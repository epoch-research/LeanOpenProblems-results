import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
An elementary uniform divisor bound via the factorization formula.
For `p ≥ 2^q`, `(a+1)^q ≤ p^a`. For the finitely many smaller primes,
`(a+1)^q ≤ (q! * 2^q) * p^a`. Their number is at most `2^q`, giving
an explicit constant independent of `n`.
-/

namespace Independent208DivisorBound

open Finset

/-- A polynomial is bounded by an exponential with an explicit factorial constant. -/
lemma succ_pow_le_factorial_mul_two_pow (a q : ℕ) :
    (a + 1) ^ q ≤ (q.factorial * 2 ^ q) * 2 ^ a := by
  have h := Nat.pow_sub_le_descFactorial (a + q) q
  have heq : a + q + 1 - q = a + 1 := by omega
  rw [heq, Nat.descFactorial_eq_factorial_mul_choose] at h
  calc
    (a + 1) ^ q ≤ q.factorial * (a + q).choose q := h
    _ ≤ q.factorial * 2 ^ (a + q) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = (q.factorial * 2 ^ q) * 2 ^ a := by rw [pow_add]; ac_rfl

/-- Large bases absorb the entire local divisor factor. -/
lemma succ_pow_le_large_base_pow (a q p : ℕ) (hp : 2 ^ q ≤ p) :
    (a + 1) ^ q ≤ p ^ a := by
  calc
    (a + 1) ^ q ≤ (2 ^ a) ^ q :=
      Nat.pow_le_pow_left (Nat.succ_le_of_lt (show a < 2 ^ a from Nat.lt_two_pow_self)) _
    _ = (2 ^ q) ^ a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ p ^ a := Nat.pow_le_pow_left hp _

/-- Uniform divisor estimate with an explicit constant. The result also covers `q = 0`. -/
theorem divisor_card_pow_le (q n : ℕ) (hn : n ≠ 0) :
    (#n.divisors) ^ q ≤ ((q.factorial * 2 ^ q) ^ (2 ^ q)) * n := by
  classical
  let B := q.factorial * 2 ^ q
  let T := 2 ^ q
  have hB : 0 < B := Nat.mul_pos (Nat.factorial_pos q) (Nat.two_pow_pos q)
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1) ^ q ≤
        (if p < T then B else 1) * p ^ n.factorization p := by
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hs : p < T
    · rw [if_pos hs]
      exact (succ_pow_le_factorial_mul_two_pow (n.factorization p) q).trans
        (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hp2 _))
    · rw [if_neg hs, one_mul]
      exact succ_pow_le_large_base_pow _ _ _ (Nat.le_of_not_gt hs)
  have hsmall : (∏ p ∈ n.primeFactors, (if p < T then B else 1)) ≤ B ^ T := by
    rw [← Finset.prod_filter]
    rw [Finset.prod_const]
    apply Nat.pow_le_pow_right hB
    have hsub : n.primeFactors.filter (fun p => p < T) ⊆ Finset.range T := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsub
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  calc
    (∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ q) ≤
        ∏ p ∈ n.primeFactors, (if p < T then B else 1) * p ^ n.factorization p :=
      Finset.prod_le_prod' hlocal
    _ = (∏ p ∈ n.primeFactors, (if p < T then B else 1)) * n := by
      rw [Finset.prod_mul_distrib]
      congr 1
      exact Nat.prod_factorization_pow_eq_self hn
    _ ≤ B ^ T * n := Nat.mul_le_mul_right n hsmall

/-- Existential form convenient for asymptotic arguments. -/
theorem exists_divisor_card_pow_le (q : ℕ) :
    ∃ C : ℕ, ∀ n > 0, (#n.divisors) ^ q ≤ C * n := by
  refine ⟨(q.factorial * 2 ^ q) ^ (2 ^ q), ?_⟩
  intro n hn
  exact divisor_card_pow_le q n hn.ne'

end Independent208DivisorBound


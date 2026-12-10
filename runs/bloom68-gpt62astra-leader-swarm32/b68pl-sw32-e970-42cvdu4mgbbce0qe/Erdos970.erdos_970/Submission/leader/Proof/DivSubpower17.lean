import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Submission.Proof.TrueWidth1

/-!
# A uniform power bound for the divisor count

The prime-factor argument is extracted from `Erdos970.Deleted5.divisors_pow`
(Deleted5.lean, f187). `divisors_subpower` supplies the hypothesis of
`Erdos970.BookCost17.tauTop_small` without importing the book.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.DivSubpower17

open Finset

private lemma factor_small (m a : ℕ) (hm : 0 < m) : (a + 1) ^ m ≤ m ^ m * 2 ^ a := by
  calc
    (a + 1) ^ m ≤ (m * (a / m + 1)) ^ m :=
      Nat.pow_le_pow_left (Nat.lt_mul_div_succ a hm) m
    _ ≤ (m * 2 ^ (a / m)) ^ m :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ Nat.lt_two_pow_self) m
    _ ≤ m ^ m * 2 ^ a := by
      rw [mul_pow, ← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self a m))

/-- Large primes `p ≥ 2 ^ m` pay for their entire divisor factor; each smaller
prime costs at most an extra `m ^ m`. -/
theorem divisors_pow (m n : ℕ) (hm : 0 < m) :
    n.divisors.card ^ m ≤ (m ^ m) ^ (2 ^ m) * n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.ne_of_gt hm]
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  calc
    ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ m ≤
        ∏ p ∈ n.primeFactors, (if p < 2 ^ m then m ^ m else 1) * p ^ n.factorization p := by
      refine prod_le_prod' fun p hp => ?_
      by_cases h : p < 2 ^ m
      · rw [if_pos h]
        exact (factor_small _ _ hm).trans <| Nat.mul_le_mul_left _ <|
          Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
      · rw [if_neg h, one_mul]
        calc
          (n.factorization p + 1) ^ m ≤ (2 ^ n.factorization p) ^ m :=
            Nat.pow_le_pow_left Nat.lt_two_pow_self _
          _ = (2 ^ m) ^ n.factorization p := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_left (Nat.le_of_not_gt h) _
    _ ≤ (m ^ m) ^ (2 ^ m) * n := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn,
        ← Finset.prod_filter, Finset.prod_const]
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (Nat.pow_pos hm)
      simpa only [Finset.card_range] using
        (card_le_card (show n.primeFactors.filter (· < 2 ^ m) ⊆ range (2 ^ m) from
          fun p hp => mem_range.mpr (mem_filter.mp hp).2))

/-- The unconditional divisor estimate in the form required by `BookCost17.tauTop_small`. -/
theorem divisors_subpower : ∀ m : ℕ, 0 < m → ∃ C : ℕ, ∀ n : ℕ,
    n.divisors.card ^ m ≤ C * (n + 1) := by
  intro m hm
  exact ⟨(m ^ m) ^ (2 ^ m), fun n =>
    (divisors_pow m n hm).trans (Nat.mul_le_mul_left _ (Nat.le_succ n))⟩

end Erdos970.DivSubpower17

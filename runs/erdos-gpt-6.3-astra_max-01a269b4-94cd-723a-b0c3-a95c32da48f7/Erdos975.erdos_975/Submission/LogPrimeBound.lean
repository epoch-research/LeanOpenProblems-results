import Mathlib

/-! # A bound for a logarithmically weighted sum over primes -/

open Finset Real

namespace Erdos975

/-- The first term of Legendre's formula already accounts for at least half of `n / p`. -/
private lemma div_le_twice_factorial_exponent {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    (n : ℝ) / p ≤ 2 * (n.factorial.factorization p : ℝ) := by
  have hv : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
    simpa only [pow_one] using
      single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp)
  have hdiv : n / p < 2 * n.factorial.factorization p := by
    have := Nat.div_pos hpn hp.pos
    omega
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp.pos)]
  exact_mod_cast (Nat.lt_mul_of_div_lt hdiv hp.pos).le

/-- Bound the weighted prime sum by comparing it with the logarithm of a factorial. -/
lemma log_prime_sum_bound {s A : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ s * Real.log (p : ℝ) ≤ A) :
    ∑ p ∈ P, s * Real.log (p : ℝ) / p ≤ 2 * A := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]
    positivity
  obtain ⟨n, hn, hmax⟩ := P.exists_max_image (fun p => p) hne
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (hP n hn).1.pos
  apply (mul_le_mul_iff_right₀ hnpos).mp
  calc
    (n : ℝ) * (∑ p ∈ P, s * log p / p)
        ≤ 2 * s * ∑ p ∈ P, (n.factorial.factorization p : ℝ) * log p := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun p hp => ?_
      calc
        _ = (n : ℝ) / p * (s * log p) := by ring
        _ ≤ 2 * (n.factorial.factorization p : ℝ) * (s * log p) :=
          mul_le_mul_of_nonneg_right (div_le_twice_factorial_exponent (hP p hp).1 (hmax p hp))
            (mul_nonneg hs (log_natCast_nonneg p))
        _ = _ := by ring
    _ ≤ 2 * s * log n.factorial := by
      rw [log_nat_eq_sum_factorization n.factorial, Finsupp.sum, Nat.support_factorization]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        have hprime := (hP p hp).1
        exact Nat.mem_primeFactors.mpr
          ⟨hprime, Nat.dvd_factorial hprime.pos (hmax p hp), n.factorial_ne_zero⟩
      · exact fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg p)
    _ ≤ 2 * s * (n * log n) := by
      rw [← log_pow]
      exact mul_le_mul_of_nonneg_left
        (log_le_log (Nat.cast_pos.mpr n.factorial_pos) (by exact_mod_cast n.factorial_le_pow))
        (by positivity)
    _ = n * (2 * (s * log n)) := by ring
    _ ≤ n * (2 * A) := by gcongr; exact (hP n hn).2

end Erdos975

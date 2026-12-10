import Submission.DivisorSieveDefs
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.PSeries

/-!
# An elementary finite prime-log estimate

The proof uses only the first term of Legendre's factorial formula.
-/

open Finset

namespace Erdos975.DivisorSieve

/-- A finite set of primes below an integer has logarithmic reciprocal sum at most
`2 * log n`. No asymptotic prime-distribution result is used. -/
theorem sum_prime_log_div_le_nat (s : Finset ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ n) :
    (∑ p ∈ s, Real.log p / p) ≤ 2 * Real.log n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlocal (p : ℕ) (hp : p ∈ s) :
      (n : ℝ) / 2 * (Real.log p / p) ≤
        ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
    obtain ⟨hpp, hpn⟩ := hs p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    have hdiv : 1 ≤ n / p := Nat.div_pos hpn hpp.pos
    have hmod := Nat.mod_lt n hpp.pos
    have heq := Nat.div_add_mod n p
    have hmul := Nat.mul_le_mul_right p hdiv
    have hfloor : n ≤ 2 * (n / p) * p := by nlinarith
    have hfloorR : (n : ℝ) ≤ 2 * (n / p : ℕ) * p := by exact_mod_cast hfloor
    have hval : n / p ≤ n.factorial.factorization p := by
      rw [Nat.factorization_factorial hpp (Nat.lt_add_of_pos_right (by decide : 0 < 2))]
      simpa using (Finset.single_le_sum (fun i (_ : i ∈ Ico 1 (Nat.log p n + 2)) =>
        Nat.zero_le (n / p ^ i)) (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp))
    have hvalR : (n / p : ℕ) ≤ (n.factorial.factorization p : ℝ) := by
      exact_mod_cast hval
    calc
      (n : ℝ) / 2 * (Real.log p / p) ≤ (n / p : ℕ) * Real.log p := by
        calc
          (n : ℝ) / 2 * (Real.log p / p) =
              ((n : ℝ) / (2 * p)) * Real.log p := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            ((div_le_iff₀ (by positivity : (0 : ℝ) < 2 * p)).mpr (by nlinarith)) hlog
      _ ≤ _ := mul_le_mul_of_nonneg_right hvalR hlog
  have hsub : s ⊆ n.factorial.primeFactors := by
    intro p hp
    obtain ⟨hpp, hpn⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpp.dvd_factorial.mpr hpn, Nat.factorial_ne_zero n⟩
  have hsum : (n : ℝ) / 2 * (∑ p ∈ s, Real.log p / p) ≤
      Real.log n.factorial := by
    rw [mul_sum, Real.log_nat_eq_sum_factorization]
    exact (Finset.sum_le_sum hlocal).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp _ => mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))))
  have hfac : Real.log n.factorial ≤ (n : ℝ) * Real.log n := by
    calc
      Real.log n.factorial ≤ Real.log ((n : ℝ) ^ n) :=
        Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
          (by exact_mod_cast Nat.factorial_le_pow n)
      _ = _ := Real.log_pow _ _
  nlinarith

/-- Real-cutoff version, valid also for `1 ≤ y < 2` and the empty prime set. -/
theorem sum_prime_log_div_le (s : Finset ℕ) (y : ℝ) (hy : 1 ≤ y)
    (hs : ∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ y) :
    (∑ p ∈ s, Real.log p / p) ≤ 2 * Real.log y := by
  have hn : 1 ≤ ⌊y⌋₊ := by exact Nat.le_floor (by simpa using hy)
  calc
    (∑ p ∈ s, Real.log p / p) ≤ 2 * Real.log (⌊y⌋₊ : ℕ) :=
      sum_prime_log_div_le_nat s _ hn (fun p hp =>
        ⟨(hs p hp).1, Nat.le_floor (hs p hp).2⟩)
    _ ≤ 2 * Real.log y := by
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast hn) (Nat.floor_le (by linarith))) (by norm_num)

end Erdos975.DivisorSieve

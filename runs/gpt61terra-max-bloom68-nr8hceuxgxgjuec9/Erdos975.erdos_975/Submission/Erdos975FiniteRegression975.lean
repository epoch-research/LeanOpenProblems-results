import Submission.Erdos975FiniteSieveBridge975

/-!
# Kernel-checked examples for the finite Erdős combinatorics

These examples check the small-divisor counting convention, both integer and
real smooth cutoffs, and the coprime residual for selected simple primes.
-/

open Finset
namespace Erdos975FiniteRegression975

open Erdos975FiniteDivisor975 Erdos975PrimeResidual975 Erdos975SmoothPrimeBand975

set_option maxRecDepth 10000

/-- The six positive divisors of 36 at most 10 are counted. -/
theorem small_divisor_example : (smallDivisors 10 36).card = 6 := by decide

/-- The lower endpoint `81^(1/4) = 3` is included. -/
theorem smooth_three_example : 3 ∈ smoothFamily 81 2 := by
  have hp : (3 : ℕ).Prime := by norm_num
  simp [smoothFamily, hp.primeFactors]

/-- A divisor smaller than the fourth-root cutoff is excluded. -/
theorem nonsmooth_two_example : 2 ∉ smoothFamily 81 2 := by
  simp [smoothFamily]

/-- The integer cutoff really transports to the stated real root inequalities. -/
theorem real_root_example : (81 : ℝ) ^ (1 / (4 : ℝ)) ≤ (3 : ℝ) ∧
    ∀ p ∈ (3 : ℕ).primeFactors, (p : ℝ) ≤ (81 : ℝ) ^ (1 / (2 : ℝ)) := by
  have hr := (mem_smoothFamily_iff_real 81 2 3 (by decide)).mp smooth_three_example
  exact ⟨hr.2.2.1, hr.2.2.2⟩

/-- Selecting 3 and 7 from `84 = 3 * 7 * 4` leaves a coprime residual. -/
theorem coprime_residual_example : ∃ u ∈ Ioc 0 84,
    (∏ p ∈ ({3, 7} : Finset ℕ), p).Coprime u ∧
    84 = (∏ p ∈ ({3, 7} : Finset ℕ), p) * u := by
  apply coprime_residual_of_simple_primes 84 (by decide) {3, 7}
  · intro p hp
    have hp' : p = 3 ∨ p = 7 := by simpa using hp
    rcases hp' with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, by norm_num, by norm_num⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  · intro p hp
    have hp' : p = 3 ∨ p = 7 := by simpa using hp
    rcases hp' with rfl | rfl
    · have hp3 : (3 : ℕ).Prime := by norm_num
      have hpos := hp3.factorization_pos_of_dvd (n := 84) (by norm_num) (by norm_num)
      have hnot : ¬ 2 ≤ (84 : ℕ).factorization 3 := by
        intro hh
        have hd : 3 ^ 2 ∣ 84 := (hp3.pow_dvd_iff_le_factorization (by norm_num)).mpr hh
        norm_num at hd
      omega
    · have hp7 : (7 : ℕ).Prime := by norm_num
      have hpos := hp7.factorization_pos_of_dvd (n := 84) (by norm_num) (by norm_num)
      have hnot : ¬ 2 ≤ (84 : ℕ).factorization 7 := by
        intro hh
        have hd : 7 ^ 2 ∣ 84 := (hp7.pow_dvd_iff_le_factorization (by norm_num)).mpr hh
        norm_num at hd
      omega

#print axioms small_divisor_example
#print axioms smooth_three_example
#print axioms nonsmooth_two_example
#print axioms real_root_example
#print axioms coprime_residual_example

end Erdos975FiniteRegression975

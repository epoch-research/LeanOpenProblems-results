import Submission.Erdos975DegreeRootUpper975
import Submission.Erdos975TwoSidedWeak975
import Submission.Erdos975PositiveShift975
import Submission.Erdos975ShiftTransport975
import Submission.Erdos975ExceptionalSets975
import Submission.Erdos975RootBandSieve975

/-!
# Integrated unconditional results for Erdos 975

This is an entry point for the new Landreau, divisor-moment, prime-power,
positive-shift, root-mean, exceptional-set, and prime-band sieve modules.
The exact specification sum satisfies an unconditional degree-based
`O_f(x (log x)^K)` upper bound.  With eventual positivity, it also has a
positive `x log x` lower bound.  The exponent `K` is not one in general;
neither the sharp upper bound nor a limiting constant is claimed here.
-/

open Polynomial Filter
open scoped Topology
namespace Erdos975Unconditional975

open Erdos975SourceAudit

/-- A positive `x log x` lower bound and the degree-based unconditional
logarithmic-power upper bound, with the prime-power root constant exposed. -/
theorem lower_and_degree_upper (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∃ C : ℕ, 0 < C ∧
      (∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
        polynomialRootCoeff f (p ^ k) ≤ (C : ℝ)) ∧
      ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
        a * x * Real.log x ≤ Erdos975.Erdos975Sum f x ∧
        Erdos975.Erdos975Sum f x ≤ A * x * (Real.log x) ^
          (C * 2 ^ (2 * f.natDegree + 1) + 1) := by
  obtain ⟨C, hC, hroot, A, hA, hupper⟩ :=
    Erdos975DegreeRootUpper975.erdos975_degree_root_mean_upper f hfdeg hirr
  obtain ⟨a, ha, hlower⟩ := Erdos975TwoSidedWeak975.erdos975_lower_log f hfdeg hirr hpos
  exact ⟨C, hC, hroot, a, ha, A, hA, hlower.and hupper⟩

/-- The result applies in every degree at least two to the irreducible Selmer
polynomials `X^d - X - 1`. -/
theorem selmer_lower_and_degree_upper (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℕ, 0 < C ∧
      (∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
        polynomialRootCoeff (X ^ d - X - 1 : ℤ[X]) (p ^ k) ≤ (C : ℝ)) ∧
      ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
        a * x * Real.log x ≤ Erdos975.Erdos975Sum (X ^ d - X - 1 : ℤ[X]) x ∧
        Erdos975.Erdos975Sum (X ^ d - X - 1 : ℤ[X]) x ≤ A * x * (Real.log x) ^
          (C * 2 ^ (2 * d + 1) + 1) := by
  obtain ⟨hdeg, hirr, hpos⟩ := Erdos975Diagnostic.selmer_admissible d hd
  simpa only [Erdos975Diagnostic.selmer_natDegree d hd] using
    (lower_and_degree_upper (X ^ d - X - 1 : ℤ[X]) hdeg hirr hpos)

/-- A concrete cubic specialization: the displayed logarithmic exponent is
`128*C+1`, where `C` bounds the cubic's prime-power root counts. -/
theorem cubic_lower_and_degree_upper :
    ∃ C : ℕ, 0 < C ∧
      (∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
        polynomialRootCoeff (X ^ 3 - X - 1 : ℤ[X]) (p ^ k) ≤ (C : ℝ)) ∧
      ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
        a * x * Real.log x ≤ Erdos975.Erdos975Sum (X ^ 3 - X - 1 : ℤ[X]) x ∧
        Erdos975.Erdos975Sum (X ^ 3 - X - 1 : ℤ[X]) x ≤ A * x * (Real.log x) ^
          (C * 128 + 1) := by
  simpa only [show 2 * 3 + 1 = 7 by decide, show 2 ^ 7 = 128 by decide] using
    selmer_lower_and_degree_upper 3 (by omega)

#print axioms Erdos975Landreau975.landreau_of_pow_bound
#print axioms Erdos975DivisorMoments975.harmonic_tau_moment_le
#print axioms Erdos975RootMajorant975.uniform_prime_power_root_bound
#print axioms Erdos975PositiveShift975.exists_nonnegative_coefficient_shift
#print axioms Erdos975ShiftTransport975.fullMoment_shift_exact
#print axioms Erdos975ShiftTransport975.spec_upper_transfer_of_shift
#print axioms Erdos975DegreeRootUpper975.erdos975_degree_root_mean_upper
#print axioms Erdos975DegreeRootUpper975.all_positive_moments_degree_root_mean
#print axioms Erdos975ExceptionalSets975.discard_sparse_divisor_exceptional_set
#print axioms Erdos975ExceptionalSets975.many_prime_inputs_second_moment_bound
#print axioms Erdos975PrimeIntervals975.prime_reciprocal_between_y_and_y_sq_le_four
#print axioms Erdos975PrimeBandSieve975.weighted_prime_band_subsets_le
#print axioms Erdos975RootBandSieve975.root_band_mass_eventually_log
#print axioms lower_and_degree_upper
#print axioms selmer_lower_and_degree_upper
#print axioms cubic_lower_and_degree_upper

end Erdos975Unconditional975

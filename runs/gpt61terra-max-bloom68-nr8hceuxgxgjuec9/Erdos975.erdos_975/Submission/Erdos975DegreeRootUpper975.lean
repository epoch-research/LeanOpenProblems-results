import Submission.Erdos975DegreeLandreau975
import Submission.Erdos975RootMeanUpper975

/-!
# Degree-based logarithmic-power upper bounds

This sharpens the fallback bound by using a degree-only Landreau exponent and
by exposing the uniform prime-power root bound.  For a nonconstant irreducible
integer polynomial `f`, write `d = f.natDegree`.  If `C` is any upper bound for
its numbers of roots modulo all prime powers, then every fixed `r > 0` satisfies

`∑_{n≤x} τ(max(f(n),0))^r ≪ x (log x)^(1 + C * 2^((2*d+1)*r))`.

The constant and threshold may depend on `f`, `C`, and `r`.  The `r = 1`
case is exactly the sum of the specification.  This does not prove the sharp
`O(x log x)` bound or existence of a normalized limit.
-/

open Polynomial Filter Finset
open scoped Topology
namespace Erdos975DegreeRootUpper975

open Erdos975SourceAudit Erdos975RootMajorant975
open Erdos975Landreau975 Erdos975DivisorMoments975 Erdos975WeightedSieve975
open Erdos975RootMeanSieve975 Erdos975WeakUpper975 Erdos975RootMeanUpper975
open Erdos975DegreeLandreau975

/-- Root-mean sieve bound with the uniform prime-power bound supplied as an
explicit parameter rather than hidden inside an existential. -/
theorem weightedRoots_rootMean_of_prime_power_bound (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (C E : ℕ)
    (hroot : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
      polynomialRootCoeff f (p ^ k) ≤ (C : ℝ)) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      weightedRoots f E N ≤ 2 * B * (N : ℝ) *
        (1 + Real.log (N : ℝ)) ^ (C * 2 ^ E + 1) := by
  obtain ⟨B, hB, hmean⟩ := rootNat_harmonic_eventual_bound f hfdeg hirr
  refine ⟨B, hB, ?_⟩
  filter_upwards [hmean, eventually_ge_atTop (2 : ℕ)] with N hmeanN hN
  let L : ℝ := 1 + Real.log (N : ℝ)
  let M := C * 2 ^ E
  have hL : 0 ≤ L := by
    dsimp [L]
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))
    linarith
  have hrootmass : 0 ≤ harmonicMass (rootNat f) N := by
    unfold harmonicMass
    positivity
  have hdivmass : 0 ≤ harmonicMass (divisorCoeff M) N := by
    unfold harmonicMass
    positivity
  have hH : 0 ≤ (harmonic N : ℝ) := by
    exact_mod_cast (harmonic_pos (by omega : N ≠ 0)).le
  have hHM : harmonicMass (divisorCoeff M) N ≤ L ^ M := by
    calc
      _ ≤ (harmonic N : ℝ) ^ M := divisorCoeff_harmonicMass_le M N (by omega)
      _ ≤ L ^ M := pow_le_pow_left₀ hH (harmonic_le_one_add_log N) M
  have hm : harmonicMass (rootNat f * divisorCoeff M) N ≤ B * L * L ^ M := by
    calc
      _ ≤ harmonicMass (rootNat f) N * harmonicMass (divisorCoeff M) N :=
        harmonicMass_mul_le _ _ _
      _ ≤ (B * L) * L ^ M := by gcongr
  have hw := weightedRoots_le_root_convolution_mass f E C N (by omega) hroot
  change weightedRoots f E N ≤ 2 * B * (N : ℝ) * L ^ (M + 1)
  calc
    weightedRoots f E N ≤ 2 * (N : ℝ) *
        harmonicMass (rootNat f * divisorCoeff M) N := hw
    _ ≤ 2 * (N : ℝ) * (B * L * L ^ M) := by gcongr
    _ = 2 * B * (N : ℝ) * L ^ (M + 1) := by rw [pow_succ]; ring

/-- An explicit upper bound for every fixed positive divisor moment, for any
supplied uniform prime-power root bound. -/
theorem fullMoment_of_prime_power_bound (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (C : ℕ)
    (hroot : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
      polynomialRootCoeff f (p ^ k) ≤ (C : ℝ)) (r : ℕ) (hr : 0 < r) :
    ∃ A > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      fullMoment f r x ≤ A * x * (Real.log x) ^
        (C * 2 ^ ((2 * f.natDegree + 1) * r) + 1) := by
  let E := (2 * f.natDegree + 1) * r
  obtain ⟨B, hB, hw⟩ := weightedRoots_rootMean_of_prime_power_bound f hfdeg hirr C E hroot
  have hconst : 0 < (2 ^ E : ℝ) * (2 * B) := by positivity
  have hnat : ∀ᶠ N : ℕ in atTop,
      divisorMoment f r N ≤ ((2 ^ E : ℝ) * (2 * B)) * (N : ℝ) *
        (1 + Real.log (N : ℝ)) ^ (C * 2 ^ E + 1) := by
    filter_upwards [hw, divisorMoment_le_weightedRoots_eventually_degree f r hr] with N hN hl
    change divisorMoment f r N ≤ (2 ^ E : ℝ) * weightedRoots f E N at hl
    calc
      divisorMoment f r N ≤ (2 ^ E : ℝ) * weightedRoots f E N := hl
      _ ≤ (2 ^ E : ℝ) * (2 * B * (N : ℝ) *
          (1 + Real.log (N : ℝ)) ^ (C * 2 ^ E + 1)) := by gcongr
      _ = _ := by ring
  obtain ⟨A, hA, hbound⟩ := real_moment_of_eventual_natural f r
    ((2 ^ E : ℝ) * (2 * B)) hconst (C * 2 ^ E + 1) hnat
  exact ⟨A, hA, by simpa only [E] using hbound⟩

/-- The exact specification sum for any explicitly supplied prime-power bound. -/
theorem erdos975_upper_of_prime_power_bound (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (C : ℕ)
    (hroot : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
      polynomialRootCoeff f (p ^ k) ≤ (C : ℝ)) :
    ∃ A > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      Erdos975.Erdos975Sum f x ≤ A * x * (Real.log x) ^
        (C * 2 ^ (2 * f.natDegree + 1) + 1) := by
  obtain ⟨A, hA, hbound⟩ := fullMoment_of_prime_power_bound f hfdeg hirr C hroot 1 (by omega)
  exact ⟨A, hA, by simpa only [fullMoment_one_eq_spec, mul_one] using hbound⟩

/-- **Unconditional degree-based upper bound for the specification**.  The
witness `C` is simultaneously a uniform bound on all prime-power root counts;
coefficients affect the implied constant and threshold, but not the displayed
Landreau exponent. -/
theorem erdos975_degree_root_mean_upper (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∃ C : ℕ, 0 < C ∧
      (∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
        polynomialRootCoeff f (p ^ k) ≤ (C : ℝ)) ∧
      ∃ A > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
        Erdos975.Erdos975Sum f x ≤ A * x * (Real.log x) ^
          (C * 2 ^ (2 * f.natDegree + 1) + 1) := by
  have hprim : f.IsPrimitive := hirr.isPrimitive hfdeg
  have hsep := Erdos975GoodPrimes.rational_separable_of_primitive_irreducible f hprim hirr
  obtain ⟨C, hC, hroot⟩ := uniform_prime_power_root_bound f hfdeg hsep
  exact ⟨C, hC, hroot, erdos975_upper_of_prime_power_bound f hfdeg hirr C hroot⟩

/-- The same prime-power root constant works simultaneously for every fixed
positive moment; the moment constant and threshold may vary with `r`. -/
theorem all_positive_moments_degree_root_mean (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∃ C : ℕ, 0 < C ∧
      (∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
        polynomialRootCoeff f (p ^ k) ≤ (C : ℝ)) ∧
      ∀ r : ℕ, 0 < r → ∃ A > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
        fullMoment f r x ≤ A * x * (Real.log x) ^
          (C * 2 ^ ((2 * f.natDegree + 1) * r) + 1) := by
  have hprim : f.IsPrimitive := hirr.isPrimitive hfdeg
  have hsep := Erdos975GoodPrimes.rational_separable_of_primitive_irreducible f hprim hirr
  obtain ⟨C, hC, hroot⟩ := uniform_prime_power_root_bound f hfdeg hsep
  exact ⟨C, hC, hroot, fun r hr ↦ fullMoment_of_prime_power_bound f hfdeg hirr C hroot r hr⟩

#print axioms weightedRoots_rootMean_of_prime_power_bound
#print axioms fullMoment_of_prime_power_bound
#print axioms erdos975_upper_of_prime_power_bound
#print axioms erdos975_degree_root_mean_upper
#print axioms all_positive_moments_degree_root_mean

end Erdos975DegreeRootUpper975

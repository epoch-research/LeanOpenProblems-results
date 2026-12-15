import Submission.Erdos975RootPositiveMean

/-!
# The positive root mean as an ideal-correction Euler product

The preceding module proves existence of a positive mean.  This module exposes
the analytic correction itself: it is absolutely summable after division by
its index, has positive mass, and supplies an explicit limit and Euler-product
formula for the canonical number field.  None of these statements is a
polynomial divisor-sum asymptotic.
-/

open Polynomial Filter Finset Topology
open scoped NumberField nonZeroDivisors
namespace Erdos975RootEulerFormula

open Erdos975SourceAudit Erdos975GoodPrimes Erdos975CanonicalField
open Erdos975ConductorFinite Erdos975IdealLocalProduct Erdos975LocalCorrection
open Erdos975GoodCorrectionSummability Erdos975BadPrimeRoots Erdos975RootPositiveMean

/-- An explicit version of the prime-power summability used in the
finite-exception reduction. -/
theorem correction_pair_summable_of_finite_exceptions
    (K : Type*) [Field K] [NumberField K] (f : ℤ[X]) (S : Finset ℕ) (C : ℝ)
    (hC : 0 ≤ C)
    (hroot : ∀ p : ℕ, p.Prime → p ∉ S → ∀ k : ℕ,
      ‖polynomialRootCoeff f (p ^ k)‖ ≤ C)
    (hfirst : ∀ p : ℕ, p.Prime → p ∉ S →
      idealCorrection K (polynomialRootCoeff f) p = 0)
    (hbad : ∀ p : Nat.Primes, (p : ℕ) ∈ S →
      Summable (fun k : ℕ ↦ ‖polynomialRootCoeff f ((p : ℕ) ^ k) /
        (((p : ℕ) ^ k : ℕ) : ℝ)‖)) :
    Summable (fun pk : Nat.Primes × ℕ ↦
      ‖idealCorrection K (polynomialRootCoeff f) ((pk.1 : ℕ) ^ (pk.2 + 1)) /
        (((pk.1 : ℕ) ^ (pk.2 + 1) : ℕ) : ℝ)‖) := by
  have hgood := good_prime_power_tails_summable K f S C hC hroot hfirst
  have hbad' := bad_prime_power_tails_summable K f S hbad
  apply (hgood.add hbad').congr
  intro ⟨p, k⟩
  by_cases hpS : (p : ℕ) ∈ S <;> simp [hpS]

/-- The canonical correction for every nonconstant irreducible integer
polynomial is absolutely summable after division by the index. -/
theorem canonical_correction_abs_summable (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f)
    [Fact (Irreducible (normalizedRat f))] :
    Summable (fun n : ℕ ↦
      ‖idealCorrection (CanonicalField f) (polynomialRootCoeff f) n / (n : ℝ)‖) := by
  obtain ⟨S, hS⟩ := canonical_good_prime_data f hfdeg hirr
  let C : ℝ := max 1 (f.natDegree : ℝ)
  have hC : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  have hroot : ∀ p : ℕ, p.Prime → p ∉ S → ∀ k : ℕ,
      ‖polynomialRootCoeff f (p ^ k)‖ ≤ C := by
    intro p hp hpS k
    cases k with
    | zero =>
        simp only [pow_zero, polynomialRootCoeff_one, norm_one]
        exact le_max_left _ _
    | succ k =>
        have h := (hS p hp hpS (k + 1) (by omega)).2.1
        rw [Real.norm_eq_abs, abs_of_nonneg (polynomialRootCoeff_nonneg f _)]
        exact h.trans (le_max_right _ _)
  have hfirst : ∀ p : ℕ, p.Prime → p ∉ S →
      idealCorrection (CanonicalField f) (polynomialRootCoeff f) p = 0 := by
    intro p hp hpS
    simpa using (hS p hp hpS 1 (by omega)).2.2
  have hbad : ∀ p : Nat.Primes, (p : ℕ) ∈ S →
      Summable (fun k : ℕ ↦ ‖polynomialRootCoeff f ((p : ℕ) ^ k) /
        (((p : ℕ) ^ k : ℕ) : ℝ)‖) := by
    intro p hpS
    letI : Fact (p : ℕ).Prime := ⟨p.property⟩
    exact root_local_norm_summable_of_separable p f hfdeg
      (rational_separable_of_primitive_irreducible f (hirr.isPrimitive hfdeg) hirr)
  have hpair := correction_pair_summable_of_finite_exceptions (CanonicalField f) f S C hC
    hroot hfirst hbad
  have hglobal := (absolute_summable_iff_prime_power_tails
    (divideByIndex (idealCorrection (CanonicalField f) (polynomialRootCoeff f)))
    (divideByIndex_multiplicative _
      (polynomialRootCorrection_multiplicative (CanonicalField f) f))).mpr
        (by simpa only [divideByIndex_apply] using hpair)
  simpa only [divideByIndex_apply] using hglobal

/-- The mass of the canonical correction is strictly positive. -/
theorem canonical_correction_mass_positive (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f)
    [Fact (Irreducible (normalizedRat f))] :
    0 < ∑' n : ℕ, idealCorrection (CanonicalField f) (polynomialRootCoeff f) n / (n : ℝ) := by
  have hlocal : ∀ p : Nat.Primes, 0 < ∑' k : ℕ,
      idealCorrection (CanonicalField f) (polynomialRootCoeff f) ((p : ℕ) ^ k) /
        (((p : ℕ) ^ k : ℕ) : ℝ) := by
    intro p
    letI : Fact (p : ℕ).Prime := ⟨p.property⟩
    exact correction_local_positive_of_irreducible (CanonicalField f) f hfdeg hirr p
  have h := positive_tsum_of_positive_local_factors
    (divideByIndex (idealCorrection (CanonicalField f) (polynomialRootCoeff f)))
    (divideByIndex_multiplicative _
      (polynomialRootCorrection_multiplicative (CanonicalField f) f))
    (by simpa only [divideByIndex_apply] using canonical_correction_abs_summable f hfdeg hirr)
    (by simpa only [divideByIndex_apply] using hlocal)
  simpa only [divideByIndex_apply] using h

/-- The mean constant is the correction mass times the positive Dedekind-zeta
residue of the canonical field. -/
theorem rootCoeff_tendsto_canonical_constant (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f)
    [Fact (Irreducible (normalizedRat f))] :
    Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Ioc 0 N, polynomialRootCoeff f q) / (N : ℝ)) atTop
      (𝓝 ((∑' n : ℕ, idealCorrection (CanonicalField f) (polynomialRootCoeff f) n /
        (n : ℝ)) * NumberField.dedekindZeta_residue (CanonicalField f))) := by
  have hlim := idealCoeff_convolution_mean (CanonicalField f)
    (idealCorrection (CanonicalField f) (polynomialRootCoeff f))
    (canonical_correction_abs_summable f hfdeg hirr)
  have hfactor : polynomialRootCoeff f =
      idealCorrection (CanonicalField f) (polynomialRootCoeff f) *
        idealCoeff (CanonicalField f) := ideal_factor _ _
  rw [← hfactor] at hlim
  exact hlim

/-- The displayed canonical mean constant is strictly positive. -/
theorem canonical_constant_positive (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f)
    [Fact (Irreducible (normalizedRat f))] :
    0 < (∑' n : ℕ, idealCorrection (CanonicalField f) (polynomialRootCoeff f) n /
      (n : ℝ)) * NumberField.dedekindZeta_residue (CanonicalField f) :=
  mul_pos (canonical_correction_mass_positive f hfdeg hirr)
    (NumberField.dedekindZeta_residue_pos (CanonicalField f))

/-- The correction mass is an Euler product with the local root series and
the finite positive product over prime ideals above each rational prime. -/
theorem canonical_correction_mass_euler_product (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f)
    [Fact (Irreducible (normalizedRat f))] :
    (∑' n : ℕ, idealCorrection (CanonicalField f) (polynomialRootCoeff f) n / (n : ℝ)) =
      ∏' p : Nat.Primes,
        (∑' k : ℕ, polynomialRootCoeff f ((p : ℕ) ^ k) /
          (((p : ℕ) ^ k : ℕ) : ℝ)) *
        (∏ P ∈ primesAbove (CanonicalField f) (p : ℕ),
          (1 - (((p : ℕ) : ℝ)⁻¹) ^ P.asIdeal.inertiaDeg ℤ)) := by
  have hm := divideByIndex_multiplicative _
    (polynomialRootCorrection_multiplicative (CanonicalField f) f)
  have habs := canonical_correction_abs_summable f hfdeg hirr
  have heuler := hm.eulerProduct_tprod (by simpa only [divideByIndex_apply] using habs)
  calc
    (∑' n : ℕ, idealCorrection (CanonicalField f) (polynomialRootCoeff f) n / (n : ℝ)) =
        ∏' p : Nat.Primes, ∑' k : ℕ,
          idealCorrection (CanonicalField f) (polynomialRootCoeff f) ((p : ℕ) ^ k) /
            (((p : ℕ) ^ k : ℕ) : ℝ) := by
      simpa only [divideByIndex_apply] using heuler.symm
    _ = _ := by
      apply tprod_congr
      intro p
      letI : Fact (p : ℕ).Prime := ⟨p.property⟩
      apply correction_local_tsum_eq (CanonicalField f) p f
      exact root_local_norm_summable_of_separable p f hfdeg
        (rational_separable_of_primitive_irreducible f (hirr.isPrimitive hfdeg) hirr)

#print axioms canonical_correction_abs_summable
#print axioms canonical_correction_mass_positive
#print axioms rootCoeff_tendsto_canonical_constant
#print axioms canonical_constant_positive
#print axioms canonical_correction_mass_euler_product

end Erdos975RootEulerFormula

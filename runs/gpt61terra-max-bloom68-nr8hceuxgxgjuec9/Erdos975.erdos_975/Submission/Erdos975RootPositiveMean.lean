import Submission.Erdos975BadPrimeRoots

/-!
# Positive mean of the congruence-root arithmetic function

For every nonconstant irreducible polynomial `f : ℤ[X]`, the average of the
number of roots modulo `q` tends to a strictly positive real constant.  This
also covers every primitive irreducible integer polynomial, without an
additional nonconstant hypothesis.  The proof uses the canonical ideal
correction, simple-root lifting at good primes, the nonmonic transformation,
and a uniform resultant bound at exceptional primes.

This root-mean theorem is a necessary input, not a proof of the divisor-sum
asymptotic in `Submission/Spec.lean`, which has additional obstacles in
degrees at least three.
-/

open Polynomial Filter Finset Topology
open scoped NumberField nonZeroDivisors
namespace Erdos975RootPositiveMean

open Erdos975SourceAudit Erdos975GoodPrimes Erdos975BadPrimeRoots
open Erdos975GoodCorrectionSummability Erdos975LocalCorrection

/-- A primitive irreducible integer polynomial cannot have degree zero. -/
theorem natDegree_ne_zero_of_primitive_irreducible (f : ℤ[X])
    (hprim : f.IsPrimitive) (hirr : Irreducible f) : f.natDegree ≠ 0 := by
  intro hdeg
  obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hdeg
  have haunit : IsUnit a := by
    apply (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim) a
    rw [← ha]
  apply hirr.not_isUnit
  rw [← ha]
  exact Polynomial.isUnit_C.mpr haunit

/-- The root count arithmetic function has a strictly positive mean for
every nonconstant irreducible integer polynomial. -/
theorem rootCoeff_positive_mean_of_irreducible (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Ioc 0 N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 c) := by
  have hprim : f.IsPrimitive := hirr.isPrimitive hfdeg
  have hsep : (f.map (Int.castRingHom ℚ)).Separable :=
    rational_separable_of_primitive_irreducible f hprim hirr
  obtain ⟨S, hS⟩ := irreducible_root_mean_reduced_to_finite_local_summability f hfdeg hirr
  apply hS
  intro p hpS
  letI : Fact (p : ℕ).Prime := ⟨p.property⟩
  exact root_local_norm_summable_of_separable p f hfdeg hsep

/-- Version with exactly the primitive irreducible hypotheses. -/
theorem rootCoeff_positive_mean_of_primitive_irreducible (f : ℤ[X])
    (hprim : f.IsPrimitive) (hirr : Irreducible f) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Ioc 0 N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 c) :=
  rootCoeff_positive_mean_of_irreducible f
    (natDegree_ne_zero_of_primitive_irreducible f hprim hirr) hirr

/-- The same theorem stated directly using the cardinality of the root set
in `ZMod q`, without the arithmetic-function wrapper. -/
theorem root_card_positive_mean_of_irreducible (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Ioc 0 N,
        (Nat.card {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).IsRoot x} : ℝ)) /
          (N : ℝ)) atTop (𝓝 c) := by
  obtain ⟨c, hc, hlim⟩ := rootCoeff_positive_mean_of_irreducible f hfdeg hirr
  refine ⟨c, hc, ?_⟩
  convert hlim using 1
  funext N
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : q ≠ 0 := (Finset.mem_Ioc.mp hq).1.ne'
  simp [polynomialRootCoeff, hq0]

/-- Direct cardinality statement for any primitive irreducible polynomial. -/
theorem root_card_positive_mean_of_primitive_irreducible (f : ℤ[X])
    (hprim : f.IsPrimitive) (hirr : Irreducible f) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Ioc 0 N,
        (Nat.card {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).IsRoot x} : ℝ)) /
          (N : ℝ)) atTop (𝓝 c) :=
  root_card_positive_mean_of_irreducible f
    (natDegree_ne_zero_of_primitive_irreducible f hprim hirr) hirr

/-- Every local correction factor is strictly positive, for any number field,
once the polynomial is nonconstant and irreducible. -/
theorem correction_local_positive_of_irreducible
    (K : Type*) [Field K] [NumberField K] (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f)
    (p : ℕ) [Fact p.Prime] :
    0 < ∑' k : ℕ,
      idealCorrection K (polynomialRootCoeff f) (p ^ k) / ((p ^ k : ℕ) : ℝ) := by
  apply correction_local_tsum_pos K p f
  exact root_local_norm_summable_of_separable p f hfdeg
    (rational_separable_of_primitive_irreducible f (hirr.isPrimitive hfdeg) hirr)

#print axioms natDegree_ne_zero_of_primitive_irreducible
#print axioms rootCoeff_positive_mean_of_irreducible
#print axioms rootCoeff_positive_mean_of_primitive_irreducible
#print axioms root_card_positive_mean_of_irreducible
#print axioms root_card_positive_mean_of_primitive_irreducible
#print axioms correction_local_positive_of_irreducible

end Erdos975RootPositiveMean

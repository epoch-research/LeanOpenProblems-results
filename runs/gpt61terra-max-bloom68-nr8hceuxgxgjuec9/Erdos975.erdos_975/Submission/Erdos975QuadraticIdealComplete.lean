import Submission.Erdos975QuadraticDiscriminantLocal
import Submission.Erdos975ArithmeticMeanTransfer

/-!
# Complete positive root mean for irreducible integer quadratics

This is a separate quadratic-specific assembly of the ideal-arithmetic route.
It uses the existing Kummer--Dedekind good-prime comparison, the ideal local
Euler-factor lemmas and the prime-power tail criteria.  The exceptional
prime convergence is supplied by the quadratic discriminant/resultant
calculation in `Erdos975QuadraticDiscriminantLocal`.

It does **not** import the character route or `Erdos975RootPositiveMean`,
invoke either admitted specification declaration, or assume a positive root
mean.  The result covers all irreducible degree-two polynomials, with no
monicity or sign condition.  The separate character route in
`Erdos975DiscriminantCharacterMean` supplies a second proof for three
complete discriminant square classes, even without irreducibility.
-/

open Polynomial Filter Finset Topology Nat
open scoped NumberField nonZeroDivisors
namespace Erdos975QuadraticIdealComplete

open Erdos975SourceAudit Erdos975GoodPrimes Erdos975BadPrimeRoots
open Erdos975CanonicalField Erdos975ConductorFinite Erdos975LocalCorrection
open Erdos975GoodCorrectionSummability Erdos975QuadraticDiscriminantLocal

private lemma ioc_eq_icc (N : ℕ) : Finset.Ioc 0 N = Finset.Icc 1 N := by
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

/-- Every irreducible integral quadratic has a strictly positive root-count
mean.  The proof constructs and controls the ideal correction and does not
invoke the existing general root-mean theorem. -/
theorem irreducible_quadratic_rootCoeff_positive_mean (f : ℤ[X])
    (hdeg : f.natDegree = 2) (hirr : Irreducible f) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Ioc 0 N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 c) := by
  have hfdeg : f.natDegree ≠ 0 := by omega
  have hdisc := irreducible_quadratic_discriminant_ne_zero f hdeg hirr
  let : Fact (Irreducible (normalizedRat f)) := ⟨normalizedRat_irreducible f hfdeg hirr⟩
  let K := CanonicalField f
  obtain ⟨S, hS⟩ := canonical_good_prime_data f hfdeg hirr
  have hroot : ∀ p : ℕ, p.Prime → p ∉ S → ∀ k : ℕ,
      ‖polynomialRootCoeff f (p ^ k)‖ ≤ 2 := by
    intro p hp hpS k
    cases k with
    | zero => simp [polynomialRootCoeff_one]
    | succ k =>
      have h := (hS p hp hpS (k + 1) (by omega)).2.1
      rw [Real.norm_eq_abs, abs_of_nonneg (polynomialRootCoeff_nonneg f _)]
      simpa [hdeg] using h
  have hfirst : ∀ p : ℕ, p.Prime → p ∉ S →
      idealCorrection K (polynomialRootCoeff f) p = 0 := by
    intro p hp hpS
    exact (hS p hp hpS 1 (by omega)).2.2
  have hbad : ∀ p : Nat.Primes, (p : ℕ) ∈ S →
      Summable (fun k : ℕ ↦ ‖polynomialRootCoeff f ((p : ℕ) ^ k) /
        (((p : ℕ) ^ k : ℕ) : ℝ)‖) := by
    intro p hpS
    exact quadratic_local_root_summable f hdeg hdisc p p.property
  have hgood := good_prime_power_tails_summable K f S 2 (by norm_num) hroot hfirst
  have hbad' := bad_prime_power_tails_summable K f S hbad
  have hpair : Summable (fun pk : Nat.Primes × ℕ ↦
      ‖idealCorrection K (polynomialRootCoeff f) ((pk.1 : ℕ) ^ (pk.2 + 1)) /
        (((pk.1 : ℕ) ^ (pk.2 + 1) : ℕ) : ℝ)‖) := by
    apply (hgood.add hbad').congr
    intro ⟨p, k⟩
    by_cases hpS : (p : ℕ) ∈ S <;> simp [hpS]
  apply positive_root_mean_of_prime_power_corrections K f hpair
  intro p
  let : Fact (p : ℕ).Prime := ⟨p.property⟩
  apply correction_local_tsum_pos K p f
  exact quadratic_local_root_summable f hdeg hdisc p p.property

/-- Root-cardinality formulation for the full admissible quadratic range. -/
theorem irreducible_quadratic_root_card_positive_mean (f : ℤ[X])
    (hdeg : f.natDegree = 2) (hirr : Irreducible f) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N,
        (Nat.card {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).IsRoot x} : ℝ)) /
          (N : ℝ)) atTop (𝓝 c) := by
  obtain ⟨c, hc, hlim⟩ := irreducible_quadratic_rootCoeff_positive_mean f hdeg hirr
  refine ⟨c, hc, ?_⟩
  convert hlim using 1
  funext N
  congr 1
  rw [ioc_eq_icc]
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
  simp [polynomialRootCoeff, hq0]

/-- The same positive mean with a real cutoff and direct root cardinalities. -/
theorem irreducible_quadratic_real_root_card_positive_mean (f : ℤ[X])
    (hdeg : f.natDegree = 2) (hirr : Irreducible f) :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
      (∑ q ∈ Finset.Icc 1 ⌊x⌋₊,
        (Nat.card {z : ZMod q // (f.map (Int.castRingHom (ZMod q))).IsRoot z} : ℝ)) / x)
      atTop (𝓝 c) := by
  obtain ⟨c, hc, hnat⟩ := irreducible_quadratic_rootCoeff_positive_mean f hdeg hirr
  have hratio := Erdos975ArithmeticMeanTransfer.arithmeticRatio_tendsto (polynomialRootCoeff f) c
    (by simpa only [Erdos975ArithmeticMeanTransfer.arithmeticSum] using hnat)
  refine ⟨c, hc, ?_⟩
  convert hratio using 1
  funext x
  simp only [Erdos975ArithmeticMeanTransfer.arithmeticRatio,
    Erdos975ArithmeticMeanTransfer.arithmeticSum, ioc_eq_icc]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
  simp [polynomialRootCoeff, hq0]

#print axioms irreducible_quadratic_rootCoeff_positive_mean
#print axioms irreducible_quadratic_root_card_positive_mean
#print axioms irreducible_quadratic_real_root_card_positive_mean
end Erdos975QuadraticIdealComplete

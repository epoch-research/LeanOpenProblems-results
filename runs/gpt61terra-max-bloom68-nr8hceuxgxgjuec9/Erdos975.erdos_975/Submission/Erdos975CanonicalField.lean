import Submission.Erdos975NonmonicNormalization

/-!
# A number field for a nonmonic polynomial

For a nonconstant irreducible `f : ℤ[X]`, its monic normalization has the
same degree and is irreducible.  We construct the corresponding number field
as an `AdjoinRoot` and its distinguished integral generator.  Its minimal
polynomial is exactly the integral normalization.  We also connect the
existing good-prime ideal/root comparison to the original `f`.

This file does not assert a root mean or the divisor asymptotic.
-/

open Polynomial
open scoped NumberField nonZeroDivisors
namespace Erdos975CanonicalField

open Erdos975SourceAudit Erdos975NonmonicNormalization

/-- The normalized polynomial regarded over `ℚ`. -/
noncomputable def normalizedRat (f : ℤ[X]) : ℚ[X] :=
  f.integralNormalization.map (Int.castRingHom ℚ)

/-- The canonical field candidate.  When `normalizedRat f` is irreducible,
Mathlib supplies its field and number-field instances. -/
abbrev CanonicalField (f : ℤ[X]) := AdjoinRoot (normalizedRat f)

theorem normalizedRat_monic (f : ℤ[X]) (hf : f ≠ 0) :
    (normalizedRat f).Monic := by
  exact (normalization_monic f hf).map (Int.castRingHom ℚ)

theorem normalizedRat_irreducible (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) : Irreducible (normalizedRat f) := by
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (normalization_monic f hirr.ne_zero).isPrimitive).mp
      (normalization_irreducible f hfdeg hirr)

section Generator
variable (f : ℤ[X]) [hIrr : Fact (Irreducible (normalizedRat f))]

lemma normalizedRat_aeval_root :
    aeval (AdjoinRoot.root (normalizedRat f)) (normalizedRat f) = 0 := by
  rw [Polynomial.aeval_def]
  have hh : algebraMap ℚ (CanonicalField f) = AdjoinRoot.of (normalizedRat f) :=
    RingHom.ext_rat _ _
  rw [hh]
  exact AdjoinRoot.eval₂_root _

lemma normalization_aeval_root :
    aeval (AdjoinRoot.root (normalizedRat f)) f.integralNormalization = 0 := by
  have hh := Polynomial.aeval_map_algebraMap ℚ (AdjoinRoot.root (normalizedRat f))
    f.integralNormalization
  rw [RingHom.ext_int (algebraMap ℤ ℚ) (Int.castRingHom ℚ)] at hh
  rw [← hh]
  exact normalizedRat_aeval_root f

/-- The root of the monic normalized polynomial is an algebraic integer. -/
noncomputable def canonicalInteger (hf : f ≠ 0) : 𝓞 (CanonicalField f) :=
  ⟨AdjoinRoot.root (normalizedRat f),
    ⟨f.integralNormalization, normalization_monic f hf, normalization_aeval_root f⟩⟩

@[simp] theorem canonicalInteger_coe (hf : f ≠ 0) :
    (canonicalInteger f hf : CanonicalField f) = AdjoinRoot.root (normalizedRat f) := rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Its integral minimal polynomial is precisely the monic normalization. -/
theorem canonicalInteger_minpoly (hf : f ≠ 0) :
    minpoly ℤ (canonicalInteger f hf) = f.integralNormalization := by
  let θ := canonicalInteger f hf
  have hrat : minpoly ℚ (AdjoinRoot.root (normalizedRat f)) = normalizedRat f := by
    exact (minpoly.eq_of_irreducible_of_monic hIrr.out (normalizedRat_aeval_root f)
      (normalizedRat_monic f hf)).symm
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions ℚ (CanonicalField f)
    θ.isIntegral
  rw [RingHom.ext_int (algebraMap ℤ ℚ) (Int.castRingHom ℚ)] at hmap
  have hmapeq : (minpoly ℤ θ).map (Int.castRingHom ℚ) =
      f.integralNormalization.map (Int.castRingHom ℚ) := by
    rw [← hmap]
    change minpoly ℚ (AdjoinRoot.root (normalizedRat f)) = normalizedRat f
    exact hrat
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmapeq

/-- The distinguished integral element generates the number field over `ℚ`. -/
theorem canonicalInteger_powerBasis (hf : f ≠ 0) :
    ∃ B : PowerBasis ℚ (CanonicalField f), B.gen = (canonicalInteger f hf : CanonicalField f) := by
  exact ⟨AdjoinRoot.powerBasis hIrr.out.ne_zero, by simp⟩

end Generator

/-- With a matching integral generator, the ideal coefficient equals the
original (possibly nonmonic) root coefficient at primes avoiding both the
leading coefficient and the conductor exponent. -/
theorem rootCoeff_eq_idealCoeff_of_normalization
    (K : Type*) [Field K] [NumberField K] (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (θ : 𝓞 K) (hmin : minpoly ℤ θ = f.integralNormalization)
    (p : ℕ) [Fact p.Prime] (hcop : f.leadingCoeff.natAbs.Coprime p)
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    polynomialRootCoeff f p = idealCoeff K p := by
  rw [rootCoeff_eq_normalization f hfdeg p hcop, ← hmin]
  simpa [polynomialRootCoeff, (Fact.out : p.Prime).ne_zero] using
    root_count_eq_idealCoeff_at_good_prime K θ p hp

/-- Hence the canonical ideal correction vanishes at every such good prime. -/
theorem correction_eq_zero_of_normalization
    (K : Type*) [Field K] [NumberField K] (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (θ : 𝓞 K) (hmin : minpoly ℤ θ = f.integralNormalization)
    (p : ℕ) [Fact p.Prime] (hcop : f.leadingCoeff.natAbs.Coprime p)
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    idealCorrection K (polynomialRootCoeff f) p = 0 := by
  exact idealCorrection_prime_eq_zero K _ (Fact.out : p.Prime) (polynomialRootCoeff_one f)
    (rootCoeff_eq_idealCoeff_of_normalization K f hfdeg θ hmin p hcop hp)

#print axioms canonicalInteger_minpoly
#print axioms canonicalInteger_powerBasis
#print axioms correction_eq_zero_of_normalization

end Erdos975CanonicalField

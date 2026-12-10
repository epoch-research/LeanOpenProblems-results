import Submission.RootArithmetic

/-!
# The number field of a nonconstant irreducible integer polynomial

`RootNumberField.K f` is exactly `AdjoinRoot (f.map (Int.castRingHom ℚ))`.
The interface uses the single instance
`Fact (Irreducible (f.map (Int.castRingHom ℚ)))`; it does **not** introduce
alternative `Field`, `Algebra`, or `NumberField` instances. Given
`hf : Irreducible f` and `hdeg : 0 < f.natDegree`, downstream proofs inside
`namespace Erdos975` (or after `open Erdos975`) can write

```
letI := RootNumberField.irreducibleFact f hf hdeg
let θ := RootNumberField.theta f
have hmin := RootNumberField.minpoly_theta f
have hgen := RootNumberField.adjoin_theta f
have hexp := RootNumberField.exponent_theta_ne_zero f
```

Mathlib then supplies `Field (RootNumberField.K f)` and
`NumberField (RootNumberField.K f)`. Keep these canonical instances rather
than installing additional field or algebra structures on this type. The
integral generator `theta f` has underlying element
`f.leadingCoeff * AdjoinRoot.root _`. Its minimal polynomial is
`f.integralNormalization`; the proof uses generation, equality of degrees,
and monic divisibility, not a second application of Gauss's lemma.
`RootNumberField.specification` collects the minimal-polynomial, generation,
and nonzero-exponent statements.

The conductor argument is adapted, with attribution below, from the supplied
checked conductor audit. Independently of irreducibility, multiplication by
the leading coefficient bijects roots of `f` and `f.integralNormalization`
modulo any positive modulus coprime to `f.leadingCoeff.natAbs`. The final
lemmas express this both for root subtypes and for the counts and arithmetic
functions from `Submission.RootArithmetic`, the only import.
-/

open Polynomial NumberField

namespace Erdos975

noncomputable section

section Conductor

open Ideal RingOfIntegers

variable {K : Type*} [Field K] [NumberField K]

/-- A primitive integral generator has a nonzero integer in its conductor.

Adapted from `RootDensityAudit.exists_nonzero_int_mem_conductor` in the supplied
checked audit `root-density-audit/ConductorBridgeAudit.lean`. The integer is the
discriminant of the rational power basis, which is both integral and nonzero. -/
theorem exists_nonzero_int_mem_conductor {θ : 𝓞 K}
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ∃ D : ℤ, D ≠ 0 ∧ algebraMap ℤ (𝓞 K) D ∈ conductor ℤ θ := by
  have hintθℚ : IsIntegral ℚ (θ : K) := θ.isIntegral_coe.tower_top
  let pb : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop' hintθℚ hgen
  have hgenθ : pb.gen = (θ : K) := PowerBasis.ofAdjoinEqTop'_gen hintθℚ hgen
  have hint : IsIntegral ℤ (Algebra.discr ℚ pb.basis) :=
    Algebra.discr_isIntegral ℚ (fun i ↦ by
      rw [pb.basis_eq_pow, hgenθ]
      exact θ.isIntegral_coe.pow _)
  obtain ⟨D, hD⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨D, ?_, ?_⟩
  · intro h0
    have hz := Algebra.discr_not_zero_of_basis ℚ pb.basis
    apply hz
    rw [← hD, h0, map_zero]
  · rw [mem_conductor_iff]
    intro b
    have key := Algebra.discr_mul_isIntegral_mem_adjoin (R := ℤ) (K := ℚ) (L := K)
      (B := pb) (hgenθ.symm ▸ θ.isIntegral_coe) (z := (b : K)) b.isIntegral_coe
    rw [← hD, hgenθ] at key
    let φ : (𝓞 K) →ₐ[ℤ] K := IsScalarTower.toAlgHom ℤ (𝓞 K) K
    have hfθ : φ θ = (θ : K) := by rw [IsScalarTower.coe_toAlgHom']
    have hAmap : (Algebra.adjoin ℤ {θ}).map φ = Algebra.adjoin ℤ {(θ : K)} := by
      rw [← Algebra.adjoin_image, Set.image_singleton, hfθ]
    have himg : (algebraMap ℤ ℚ D) • (b : K) = φ (algebraMap ℤ (𝓞 K) D * b) := by
      have key1 : φ (algebraMap ℤ (𝓞 K) D * b) = algebraMap ℤ K D * (b : K) := by
        rw [map_mul, IsScalarTower.coe_toAlgHom',
          ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K]
      rw [key1, Algebra.smul_def]
      simp
    rw [himg, ← hAmap] at key
    obtain ⟨y, hyA, hyeq⟩ := key
    rwa [(FaithfulSMul.algebraMap_injective (𝓞 K) K) hyeq] at hyA

/-- The conductor exponent is nonzero for an integral generator of the whole
number field. It need not be nonzero for an arbitrary integral element.

Adapted from `RootDensityAudit.exponent_ne_zero` in the same checked conductor
audit as `exists_nonzero_int_mem_conductor`. -/
theorem exponent_ne_zero_of_adjoin_eq_top {θ : 𝓞 K}
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : RingOfIntegers.exponent θ ≠ 0 := by
  obtain ⟨D, hD, hmem⟩ := exists_nonzero_int_mem_conductor hgen
  have hmem' : D ∈ under ℤ (conductor ℤ θ) := Ideal.mem_comap.mpr hmem
  rw [← Int.ideal_span_absNorm_eq_self (under ℤ (conductor ℤ θ)),
    Ideal.mem_span_singleton] at hmem'
  intro hzero
  change absNorm (under ℤ (conductor ℤ θ)) = 0 at hzero
  rw [hzero, Nat.cast_zero, zero_dvd_iff] at hmem'
  exact hD hmem'

end Conductor

namespace RootNumberField

/-- Gauss's lemma in the form needed to construct the number field. -/
theorem irreducible_map_rat (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) : Irreducible (f.map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (hf.isPrimitive hdeg.ne')).mp hf

/-- Install this fact locally with `letI`; all field structures are then the
canonical Mathlib structures on `AdjoinRoot`. This is deliberately not a global
instance depending on a chosen proof of irreducibility of `f`. -/
theorem irreducibleFact (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) : Fact (Irreducible (f.map (Int.castRingHom ℚ))) :=
  ⟨irreducible_map_rat f hf hdeg⟩

/-- The fixed number-field type. Its field and number-field instances require
`Fact (Irreducible (f.map (Int.castRingHom ℚ)))`. -/
abbrev K (f : Polynomial ℤ) : Type := AdjoinRoot (f.map (Int.castRingHom ℚ))

variable (f : Polynomial ℤ) [Fact (Irreducible (f.map (Int.castRingHom ℚ)))]

lemma polynomial_ne_zero : f ≠ 0 := by
  intro h
  exact (Fact.out : Irreducible (f.map (Int.castRingHom ℚ))).ne_zero (by simp [h])

lemma leadingCoeff_ne_zero : f.leadingCoeff ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr (polynomial_ne_zero f)

/-- The distinguished, not necessarily integral, root of `f`. -/
def alpha : K f := AdjoinRoot.root _

@[simp] theorem aeval_alpha : aeval (alpha f) f = 0 := by
  change aeval (AdjoinRoot.root (f.map (Int.castRingHom ℚ))) f = 0
  rw [AdjoinRoot.aeval_eq_of_algebra]
  exact AdjoinRoot.mk_self

/-- Clearing the leading coefficient makes the distinguished root integral. -/
def scaledRoot : K f := algebraMap ℤ (K f) f.leadingCoeff * alpha f

@[simp] theorem aeval_scaledRoot : aeval (scaledRoot f) f.integralNormalization = 0 :=
  Polynomial.integralNormalization_aeval_eq_zero (aeval_alpha f)
    (fun _ hx ↦ Int.cast_eq_zero.mp hx)

theorem isIntegral_scaledRoot : IsIntegral ℤ (scaledRoot f) :=
  ⟨f.integralNormalization, f.monic_integralNormalization (polynomial_ne_zero f),
    aeval_scaledRoot f⟩

/-- The integral primitive generator used in the Kummer--Dedekind bridge. -/
def theta : 𝓞 (K f) := ⟨scaledRoot f, isIntegral_scaledRoot f⟩

@[simp] theorem coe_theta :
    (theta f : K f) = algebraMap ℤ (K f) f.leadingCoeff * alpha f := rfl

@[simp] theorem aeval_theta : aeval (theta f) f.integralNormalization = 0 := by
  apply RingOfIntegers.coe_injective (K := K f)
  rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
  exact aeval_scaledRoot f

/-- Multiplication by a nonzero rational scalar does not change the generated
algebra: recovering `alpha f` from `theta f` proves that `theta f` is primitive. -/
theorem adjoin_theta : Algebra.adjoin ℚ {(theta f : K f)} = ⊤ := by
  have hmem : alpha f ∈ Algebra.adjoin ℚ {(theta f : K f)} := by
    have h := (Algebra.adjoin ℚ {(theta f : K f)}).smul_mem
      (Algebra.self_mem_adjoin_singleton ℚ (theta f : K f)) ((f.leadingCoeff : ℚ)⁻¹)
    simpa [coe_theta, Algebra.smul_def, ← mul_assoc, leadingCoeff_ne_zero f] using h
  have htop : Algebra.adjoin ℚ {alpha f} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
  apply top_unique
  rw [← htop]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hmem)

/-- The rational power basis with generator `theta f`. -/
def powerBasis : PowerBasis ℚ (K f) :=
  PowerBasis.ofAdjoinEqTop (theta f).isIntegral_coe.tower_top (adjoin_theta f)

@[simp] theorem powerBasis_gen : (powerBasis f).gen = (theta f : K f) :=
  PowerBasis.ofAdjoinEqTop_gen _ _

/-- The degree of the constructed field is the degree of the original polynomial. -/
theorem finrank_eq_natDegree : Module.finrank ℚ (K f) = f.natDegree := by
  calc
    Module.finrank ℚ (K f) = (f.map (Int.castRingHom ℚ)).natDegree :=
      (AdjoinRoot.powerBasis
        (Fact.out : Irreducible (f.map (Int.castRingHom ℚ))).ne_zero).finrank
    _ = f.natDegree := Polynomial.natDegree_map_eq_of_injective Int.cast_injective f

@[simp] theorem powerBasis_dim : (powerBasis f).dim = f.natDegree :=
  (powerBasis f).finrank.symm.trans (finrank_eq_natDegree f)

/-- The integral minimal polynomial has the full field degree. -/
theorem natDegree_minpoly_theta : (minpoly ℤ (theta f)).natDegree = f.natDegree := by
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions ℚ (K f) (theta f).isIntegral
  have h := (powerBasis f).natDegree_minpoly
  rwa [powerBasis_gen, hmap, (minpoly.monic (theta f).isIntegral).natDegree_map,
    powerBasis_dim] at h

/-- Identify the minimal polynomial using monic divisibility and equality of
natural degrees. No irreducibility proof for the normalization is needed. -/
@[simp] theorem minpoly_theta : minpoly ℤ (theta f) = f.integralNormalization := by
  apply (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (theta f).isIntegral)
    (f.monic_integralNormalization (polynomial_ne_zero f))
    (minpoly.isIntegrallyClosed_dvd (theta f).isIntegral (aeval_theta f)) ?_).symm
  rw [Polynomial.natDegree_integralNormalization, natDegree_minpoly_theta]

/-- The integral primitive generator has a nonzero Kummer--Dedekind exponent. -/
theorem exponent_theta_ne_zero : RingOfIntegers.exponent (theta f) ≠ 0 :=
  exponent_ne_zero_of_adjoin_eq_top (adjoin_theta f)

/-- A positive form of `exponent_theta_ne_zero`, convenient for exceptional
prime sets and products of nonzero moduli. -/
theorem exponent_theta_pos : 0 < RingOfIntegers.exponent (theta f) :=
  Nat.pos_of_ne_zero (exponent_theta_ne_zero f)

/-- The primary interface, collected into a single proposition for consumers
that do not need the explicitly exposed power basis. -/
theorem specification :
    minpoly ℤ (theta f) = f.integralNormalization ∧
      Algebra.adjoin ℚ {(theta f : K f)} = ⊤ ∧
      RingOfIntegers.exponent (theta f) ≠ 0 :=
  ⟨minpoly_theta f, adjoin_theta f, exponent_theta_ne_zero f⟩

end RootNumberField

/- Root counts away from the leading coefficient.

These results are independent of irreducibility and of the number-field
construction. They work in arbitrary commutative rings, including the composite
moduli `ZMod q`: the relevant hypothesis is a *unit*, not merely nonvanishing.
-/

/-- Multiplication by the leading coefficient bijects roots of a nonconstant
polynomial with roots of its integral normalization whenever that coefficient
is a unit. This uses root subtypes, not the domain-only `Polynomial.roots`. -/
def polynomialRootsEquivIntegralNormalization (f : Polynomial ℤ) (hdeg : 0 < f.natDegree)
    {R : Type*} [CommRing R] (ha : IsUnit (f.leadingCoeff : R)) :
    {x : R // f.eval₂ (Int.castRingHom R) x = 0} ≃
      {x : R // f.integralNormalization.eval₂ (Int.castRingHom R) x = 0} := by
  refine ha.unit.mulLeft.subtypeEquiv (fun x ↦ ?_)
  change f.eval₂ (Int.castRingHom R) x = 0 ↔
    f.integralNormalization.eval₂ (Int.castRingHom R) ((ha.unit : R) * x) = 0
  have heval :=
    Polynomial.integralNormalization_eval₂_leadingCoeff_mul hdeg (Int.castRingHom R) x
  simp only [Int.coe_castRingHom] at heval
  rw [ha.unit_spec, heval]
  exact (IsUnit.pow (f.natDegree - 1) ha).mul_right_eq_zero.symm

@[simp] theorem polynomialRootsEquivIntegralNormalization_apply (f : Polynomial ℤ)
    (hdeg : 0 < f.natDegree) {R : Type*} [CommRing R]
    (ha : IsUnit (f.leadingCoeff : R))
    (x : {x : R // f.eval₂ (Int.castRingHom R) x = 0}) :
    (polynomialRootsEquivIntegralNormalization f hdeg ha x : R) =
      (f.leadingCoeff : R) * (x : R) := by
  change (ha.unit : R) * (x : R) = _
  rw [ha.unit_spec]

/-- The leading coefficient is invertible modulo any coprime modulus. -/
lemma isUnit_leadingCoeff_zmod (f : Polynomial ℤ) {q : ℕ}
    (hcop : q.Coprime f.leadingCoeff.natAbs) : IsUnit (f.leadingCoeff : ZMod q) := by
  apply (ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
  exact hcop

/-- Root counts as cardinalities agree away from the leading coefficient.
The equivalence itself does not require a positive modulus. -/
theorem nat_card_polynomialRoots_integralNormalization (f : Polynomial ℤ)
    (hdeg : 0 < f.natDegree) {q : ℕ} (hcop : q.Coprime f.leadingCoeff.natAbs) :
    Nat.card {x : ZMod q // f.eval₂ (Int.castRingHom (ZMod q)) x = 0} =
      Nat.card {x : ZMod q //
        f.integralNormalization.eval₂ (Int.castRingHom (ZMod q)) x = 0} :=
  Nat.card_congr (polynomialRootsEquivIntegralNormalization f hdeg
    (isUnit_leadingCoeff_zmod f hcop))

/-- The representative root counts of `f` and its integral normalization agree
at every positive modulus coprime to the leading coefficient. -/
theorem residueCount_polynomial_integralNormalization (f : Polynomial ℤ)
    (hdeg : 0 < f.natDegree) {q : ℕ} (hq : 0 < q)
    (hcop : q.Coprime f.leadingCoeff.natAbs) :
    residueCount (polynomialDivisibility f) q =
      residueCount (polynomialDivisibility f.integralNormalization) q := by
  rw [residueCount_polynomial_eq_nat_card f hq,
    residueCount_polynomial_eq_nat_card f.integralNormalization hq]
  exact nat_card_polynomialRoots_integralNormalization f hdeg hcop

/-- The same normalization invariance for the real arithmetic functions. -/
theorem polynomialRootArithmetic_integralNormalization (f : Polynomial ℤ)
    (hdeg : 0 < f.natDegree) {q : ℕ} (hq : 0 < q)
    (hcop : q.Coprime f.leadingCoeff.natAbs) :
    polynomialRootArithmetic f q = polynomialRootArithmetic f.integralNormalization q := by
  simp only [polynomialRootArithmetic_apply,
    residueCount_polynomial_integralNormalization f hdeg hq hcop]

end

end Erdos975

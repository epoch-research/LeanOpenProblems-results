import Mathlib

/-!
# Universal constructible projection and geometric-point semantics

This module uses qualitative Chevalley over the *original coefficient ring*.
Thus its finite output is chosen before any specialization to a field.  The
Nullstellensatz bridge below supplies the geometric, not merely spectral,
meaning of that output.  No point-count lower estimate is used.
-/

noncomputable section

namespace Erdos571Lower

open PrimeSpectrum

universe u v w

variable {R : Type u} {S : Type v} {K : Type w}
variable [CommRing R] [CommRing S] [Field K]

/-- Satisfaction of one basic constructible formula by a field-valued homomorphism. -/
def BasicHolds (B : BasicConstructibleSetData R) (φ : R →+* K) : Prop :=
  (∀ i, φ (B.g i) = 0) ∧ φ B.f ≠ 0

/-- Satisfaction of a finite disjunction of basic constructible formulas. -/
def Holds (D : ConstructibleSetData R) (φ : R →+* K) : Prop :=
  ∃ B ∈ D, BasicHolds B φ

/-- The spectral point attached to a field-valued homomorphism. -/
def kernelPoint (φ : R →+* K) : PrimeSpectrum R :=
  ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩

@[simp] theorem mem_kernelPoint (φ : R →+* K) (r : R) :
    r ∈ (kernelPoint φ).asIdeal ↔ φ r = 0 := Iff.rfl

@[simp] theorem kernelPoint_mem_basic (B : BasicConstructibleSetData R) (φ : R →+* K) :
    kernelPoint φ ∈ B.toSet ↔ BasicHolds B φ := by
  simp [BasicConstructibleSetData.toSet, PrimeSpectrum.mem_zeroLocus, BasicHolds,
    Set.range_subset_iff, kernelPoint]

@[simp] theorem kernelPoint_mem (D : ConstructibleSetData R) (φ : R →+* K) :
    kernelPoint φ ∈ D.toSet ↔ Holds D φ := by
  simp [ConstructibleSetData.toSet, Holds]

@[simp] theorem basicHolds_map (B : BasicConstructibleSetData R)
    (f : R →+* S) (φ : S →+* K) :
    BasicHolds (B.map f) φ ↔ BasicHolds B (φ.comp f) := Iff.rfl

@[simp] theorem holds_map (D : ConstructibleSetData R)
    (f : R →+* S) (φ : S →+* K) :
    Holds (D.map f) φ ↔ Holds D (φ.comp f) := by
  classical
  simp [Holds, ConstructibleSetData.map]

@[simp] theorem comap_kernelPoint (f : R →+* S) (φ : S →+* K) :
    PrimeSpectrum.comap f (kernelPoint φ) = kernelPoint (φ.comp f) := rfl

section Nullstellensatz

variable {k L σ : Type*} [Field k] [Field L] [Algebra k K] [Algebra k L]
variable [IsAlgClosed K] [Finite σ]

/-- A basic constructible system over a field which has a point in *any*
extension field has a point in every algebraically closed extension field.
The proof uses the strong Nullstellensatz to handle the inequation directly. -/
theorem basic_point_descent (B : BasicConstructibleSetData (MvPolynomial σ k))
    (y : σ → L) (hy : BasicHolds B (MvPolynomial.aeval y).toRingHom) :
    ∃ x : σ → K, BasicHolds B (MvPolynomial.aeval x).toRingHom := by
  classical
  let I : Ideal (MvPolynomial σ k) := Ideal.span (Set.range B.g)
  have hI : I ≤ RingHom.ker (MvPolynomial.aeval y).toRingHom := by
    apply Ideal.span_le.mpr
    rintro p ⟨i, rfl⟩
    exact hy.1 i
  have hf : B.f ∉ I.radical := by
    intro h
    obtain ⟨n, hn⟩ := h
    have he : MvPolynomial.aeval y (B.f ^ n) = 0 := hI hn
    rw [map_pow] at he
    exact hy.2 (eq_zero_of_pow_eq_zero he)
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) I] at hf
  change ¬ (∀ x ∈ MvPolynomial.zeroLocus K I, MvPolynomial.aeval x B.f = 0) at hf
  push Not at hf
  obtain ⟨x, hx, hfx⟩ := hf
  refine ⟨x, ⟨fun i ↦ ?_, hfx⟩⟩
  exact hx _ (Ideal.subset_span (Set.mem_range_self i))

end Nullstellensatz

/-- The coefficient map to a field factors through the residue field at its
kernel.  This is an embedding of fields, even when the original ring map is
neither injective nor surjective. -/
def kernelResidueLift (φ : R →+* K) : (kernelPoint φ).asIdeal.ResidueField →+* K :=
  Ideal.ResidueField.lift (kernelPoint φ).asIdeal φ le_rfl (by
    intro r hr
    exact isUnit_iff_ne_zero.mpr hr)

@[simp] theorem kernelResidueLift_algebraMap (φ : R →+* K) (r : R) :
    kernelResidueLift φ (algebraMap R (kernelPoint φ).asIdeal.ResidueField r) = φ r := by
  exact Ideal.ResidueField.lift_algebraMap _ _ _ _ _


@[simp] theorem kernelPoint_residue (P : PrimeSpectrum R) :
    kernelPoint (algebraMap R P.asIdeal.ResidueField) = P := by
  apply PrimeSpectrum.ext
  change RingHom.ker (algebraMap R P.asIdeal.ResidueField) = P.asIdeal
  exact Ideal.ker_algebraMap_residueField P.asIdeal

section Projection

variable {σ : Type*} [Finite σ] [IsAlgClosed K]

/-- A prime in a basic constructible set lying over `ker φ` gives an actual
`K`-point in that constructible fiber.  The residue field of `ker φ` is the
common coefficient field in the Nullstellensatz descent. -/
theorem basic_point_of_prime (B : BasicConstructibleSetData (MvPolynomial σ R))
    (φ : R →+* K) (Q : PrimeSpectrum (MvPolynomial σ R))
    (hQ : PrimeSpectrum.comap MvPolynomial.C Q = kernelPoint φ)
    (hB : Q ∈ B.toSet) :
    ∃ x : σ → K, BasicHolds B (MvPolynomial.eval₂Hom φ x) := by
  let k := (kernelPoint φ).asIdeal.ResidueField
  let L := Q.asIdeal.ResidueField
  let α : k →+* K := kernelResidueLift φ
  let β : k →+* L := Ideal.ResidueField.map (kernelPoint φ).asIdeal Q.asIdeal
    MvPolynomial.C (congrArg PrimeSpectrum.asIdeal hQ.symm)
  let : Algebra k K := α.toAlgebra
  let : Algebra k L := β.toAlgebra
  let B' := B.map (MvPolynomial.map (algebraMap R k))
  let y : σ → L := fun i ↦ algebraMap (MvPolynomial σ R) L (MvPolynomial.X i)
  have heL : (MvPolynomial.aeval y).toRingHom.comp
      (MvPolynomial.map (algebraMap R k)) = algebraMap (MvPolynomial σ R) L := by
    ext r
    · simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      change β (algebraMap R k r) = algebraMap (MvPolynomial σ R) L (MvPolynomial.C r)
      exact Ideal.ResidueField.map_algebraMap (kernelPoint φ).asIdeal Q.asIdeal
          MvPolynomial.C (congrArg PrimeSpectrum.asIdeal hQ.symm) r
    · simp [y]
  have hy : BasicHolds B' (MvPolynomial.aeval y).toRingHom := by
    change BasicHolds (B.map _) _
    rw [basicHolds_map, heL]
    apply (kernelPoint_mem_basic B _).mp
    change kernelPoint (algebraMap _ Q.asIdeal.ResidueField) ∈ B.toSet
    rwa [kernelPoint_residue]
  obtain ⟨x, hx⟩ := basic_point_descent (K := K) B' y hy
  refine ⟨x, ?_⟩
  have heK : (MvPolynomial.aeval x).toRingHom.comp
      (MvPolynomial.map (algebraMap R k)) = MvPolynomial.eval₂Hom φ x := by
    ext r
    · simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C]
      change kernelResidueLift φ (algebraMap R k r) = φ r
      exact kernelResidueLift_algebraMap φ r
    · simp
  change BasicHolds (B.map _) _ at hx
  rwa [basicHolds_map, heK] at hx

/-- **Geometric specialization bridge.** The image on prime spectra detects
existence of points in every algebraically closed specialization, including
specializations with nonmaximal kernel. -/
theorem kernelPoint_mem_projection_iff
    (D : ConstructibleSetData (MvPolynomial σ R)) (φ : R →+* K) :
    kernelPoint φ ∈ PrimeSpectrum.comap MvPolynomial.C '' D.toSet ↔
      ∃ x : σ → K, Holds D (MvPolynomial.eval₂Hom φ x) := by
  constructor
  · rintro ⟨Q, hQ, he⟩
    simp only [ConstructibleSetData.toSet, Set.mem_iUnion] at hQ
    obtain ⟨B, hBD, hB⟩ := hQ
    obtain ⟨x, hx⟩ := basic_point_of_prime B φ Q he hB
    exact ⟨x, B, hBD, hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨kernelPoint (MvPolynomial.eval₂Hom φ x),
      (kernelPoint_mem D _).mpr hx, ?_⟩
    rw [comap_kernelPoint]
    congr 1
    ext r
    simp

/-- Qualitative Chevalley chooses one finite list over `R`, before *any* field
or parameter specialization.  In particular the number of pieces and all
degrees of this list are fixed for a universal ring such as `ℤ[params]`. -/
theorem exists_projection_data (D : ConstructibleSetData (MvPolynomial σ R)) :
    ∃ E : ConstructibleSetData R,
      E.toSet = PrimeSpectrum.comap MvPolynomial.C '' D.toSet := by
  apply PrimeSpectrum.exists_constructibleSetData_iff.mpr
  apply PrimeSpectrum.isConstructible_comap_image _ D.isConstructible_toSet
  change (algebraMap R (MvPolynomial σ R)).FinitePresentation
  exact RingHom.finitePresentation_algebraMap.mpr inferInstance

/-- Point semantics of *any* spectral projection output.  This formulation
allows an output chosen once over the universal ring to be reused in fields
of arbitrary characteristics and universes. -/
theorem projection_data_spec
    (D : ConstructibleSetData (MvPolynomial σ R)) (E : ConstructibleSetData R)
    (hE : E.toSet = PrimeSpectrum.comap MvPolynomial.C '' D.toSet)
    (φ : R →+* K) :
    Holds E φ ↔ ∃ x : σ → K, Holds D (MvPolynomial.eval₂Hom φ x) := by
  rw [← kernelPoint_mem, hE, kernelPoint_mem_projection_iff]

end Projection

end Erdos571Lower

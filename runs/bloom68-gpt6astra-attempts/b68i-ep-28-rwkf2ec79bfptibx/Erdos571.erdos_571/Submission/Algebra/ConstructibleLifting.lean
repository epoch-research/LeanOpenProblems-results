/-
Portions copyright (c) 2026 The Tau Ceti contributors.
Portions copyright (c) 2024 Yaël Dillies, Andrew Yang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.Tactic

/-!
# Lifting prescribed algebraically closed points through constructible charts

The point-lifting proof `exists_comp_eq_of_comap_eq_ker` is adapted from the
Apache-2.0 Tau Ceti contributors' private lemma of that name in
`TauCeti/RingTheory/FiniteType/FaithfullyFlatPoints.lean`, via the compiled
`Lower-audit.lean` research proof.  Only Mathlib is a dependency here.

The explicit chart below is essential: lifting through the original ring alone
would not preserve the inequation in a basic constructible piece.
-/

namespace Erdos571Proof.Constructible

/-- The weak Nullstellensatz in the finite-type form used for fibers.
Incorporated from `LowerRouteAudit.finite_type_has_point` in the research
`erdos571-research/Lower-audit.lean`. -/
theorem finite_type_has_point (L A : Type*) [Field L] [IsAlgClosed L]
    [CommRing A] [Nontrivial A] [Algebra L A] [Algebra.FiniteType L A] :
    Nonempty (A →ₐ[L] L) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing L (A ⧸ m)
  exact ⟨(IsAlgClosed.lift : (A ⧸ m) →ₐ[L] L).comp (Ideal.Quotient.mkₐ L m)⟩

open scoped TensorProduct in
/-- Adaptation of the private point-lifting lemma in
TauCeti/RingTheory/FiniteType/FaithfullyFlatPoints.lean (Apache-2.0,
Tau Ceti contributors).  The finite-type Nullstellensatz above replaces its
TauCeti-specific point-separation dependency.  No global spectral surjectivity
or faithful-flatness hypothesis is needed: one prime over the specified kernel suffices. -/
theorem exists_comp_eq_of_comap_eq_ker
    {k A B K : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Field K] [Algebra k K] [IsAlgClosed K]
    (f : A →ₐ[k] B) (hft : f.FiniteType) (p : A →ₐ[k] K)
    (P : PrimeSpectrum B)
    (hP : PrimeSpectrum.comap f.toRingHom P =
      ⟨RingHom.ker p.toRingHom, RingHom.ker_isPrime p.toRingHom⟩) :
    ∃ q : B →ₐ[k] K, q.comp f = p := by
  have hPcomap : P.asIdeal.comap f.toRingHom = RingHom.ker p.toRingHom := by
    simpa only [PrimeSpectrum.comap_asIdeal] using congrArg PrimeSpectrum.asIdeal hP
  let D := A ⧸ RingHom.ker p.toRingHom
  let C := B ⧸ P.asIdeal
  let g : D →ₐ[k] C :=
    Ideal.quotientMapₐ P.asIdeal f (le_of_eq hPcomap.symm)
  let p' : D →ₐ[k] K := Ideal.kerLiftAlg p
  have hgcomp :
      g.comp (Ideal.Quotient.mkₐ k (RingHom.ker p.toRingHom)) =
        (Ideal.Quotient.mkₐ k P.asIdeal).comp f :=
    Ideal.quotient_map_comp_mkₐ P.asIdeal f (le_of_eq hPcomap.symm)
  have hg : Function.Injective g := by
    apply Ideal.quotientMap_injective' (H := le_of_eq hPcomap.symm)
    exact le_of_eq hPcomap
  have hp' : Function.Injective p' := Ideal.kerLiftAlg_injective p
  have hgFiniteType : g.FiniteType := by
    apply AlgHom.FiniteType.of_comp_finiteType
      (f := Ideal.Quotient.mkₐ k (RingHom.ker p.toRingHom)) (g := g)
    rw [hgcomp]
    exact hft.comp_surjective (Ideal.Quotient.mkₐ_surjective k P.asIdeal)
  algebraize [g.toRingHom, p'.toRingHom]
  let _ : IsScalarTower k D C :=
    IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  let _ : IsScalarTower k D K :=
    IsScalarTower.of_algebraMap_eq' p'.comp_algebraMap.symm
  let _ : Algebra.FiniteType D C := hgFiniteType
  let _ : Nontrivial (K ⊗[D] C) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain D K C hp' hg
  obtain ⟨q'⟩ := finite_type_has_point K (K ⊗[D] C)
  let q'' : C →ₐ[D] K := (AlgHom.liftEquiv D K C K).symm q'
  let q : B →ₐ[k] K :=
    (q''.restrictScalars k).comp (Ideal.Quotient.mkₐ k P.asIdeal)
  refine ⟨q, AlgHom.ext fun a ↦ ?_⟩
  calc
    q (f a) = q'' ((Ideal.Quotient.mkₐ k P.asIdeal) (f a)) := by
      simp only [q, AlgHom.comp_apply, AlgHom.restrictScalars_apply]
    _ = q'' (g ((Ideal.Quotient.mkₐ k (RingHom.ker p.toRingHom)) a)) := by
      have ha := DFunLike.congr_fun hgcomp a
      simp only [AlgHom.comp_apply] at ha
      rw [← ha]
    _ = q'' (g (Ideal.Quotient.mk (RingHom.ker p.toRingHom) a)) := by
      rw [Ideal.Quotient.mkₐ_eq_mk]
    _ = p' (Ideal.Quotient.mk (RingHom.ker p.toRingHom) a) := q''.commutes _
    _ = p a := Ideal.kerLiftAlg_mk p a

/-- The prime kernel of a field-valued algebra point. -/
def algPoint {k A K : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (p : A →ₐ[k] K) : PrimeSpectrum A :=
  ⟨RingHom.ker p.toRingHom, RingHom.ker_isPrime p.toRingHom⟩

@[simp]
theorem comap_algPoint {k A B K : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Field K] [Algebra k K]
    (f : A →ₐ[k] B) (p : B →ₐ[k] K) :
    PrimeSpectrum.comap f.toRingHom (algPoint p) = algPoint (p.comp f) := by
  ext a
  rfl

universe v

/-- Each basic constructible subset is the spectral image of an explicit finite-type
quotient/localization chart.  No finite-presentation property of the abstract
`exists_range_eq_of_isConstructible` witness is assumed.  The chart and spectral
range calculation follow that Mathlib theorem (Yaël Dillies and Andrew Yang),
with the finite-type algebra map supplied explicitly here. -/
theorem basic_exists_chart {k : Type*} {B : Type v} [CommRing k] [CommRing B]
    [Algebra k B] (C : PrimeSpectrum.BasicConstructibleSetData B) :
    ∃ (D : Type v) (_ : CommRing D) (_ : Algebra k D) (g : B →ₐ[k] D),
      g.FiniteType ∧ Set.range (PrimeSpectrum.comap g.toRingHom) = C.toSet := by
  let I := Ideal.span (Set.range C.g)
  let r := Ideal.Quotient.mk I C.f
  let D := Localization.Away r
  let g : B →ₐ[k] D := (IsScalarTower.toAlgHom k (B ⧸ I) D).comp (Ideal.Quotient.mkₐ k I)
  refine ⟨D, inferInstance, inferInstance, g, ?_, ?_⟩
  · apply AlgHom.FiniteType.comp
    · change (algebraMap (B ⧸ I) D).FiniteType
      rw [RingHom.finiteType_algebraMap]
      exact IsLocalization.finiteType_of_monoid_fg (Submonoid.powers r) D
    · exact AlgHom.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective k I)
  · change Set.range (PrimeSpectrum.comap
      ((algebraMap (B ⧸ I) D).comp (Ideal.Quotient.mk I))) = C.toSet
    rw [PrimeSpectrum.comap_comp, Set.range_comp,
      PrimeSpectrum.localization_away_comap_range D r]
    change PrimeSpectrum.comap (Ideal.Quotient.mk I) ''
      (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I C.f) : Set _) = C.toSet
    rw [← PrimeSpectrum.comap_basicOpen, TopologicalSpace.Opens.coe_comap,
      ContinuousMap.coe_mk, Set.image_preimage_eq_inter_range,
      range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      PrimeSpectrum.BasicConstructibleSetData.toSet, Set.sdiff_eq_compl_inter,
      PrimeSpectrum.basicOpen_eq_zeroLocus_compl, Ideal.mk_ker,
      PrimeSpectrum.zeroLocus_span]

/-- A point in the spectral image of a constructible set lifts to a point in that
constructible set, with its prescribed restriction. -/
theorem exists_point_mem_of_mem_image {k A B K : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [Field K] [Algebra k K] [IsAlgClosed K]
    (f : A →ₐ[k] B) (hft : f.FiniteType) (p : A →ₐ[k] K)
    (S : PrimeSpectrum.ConstructibleSetData B)
    (hp : algPoint p ∈ PrimeSpectrum.comap f.toRingHom '' S.toSet) :
    ∃ q : B →ₐ[k] K, q.comp f = p ∧ algPoint q ∈ S.toSet := by
  obtain ⟨P, hPS, hP⟩ := hp
  obtain ⟨C, hCS, hPC⟩ := Set.mem_iUnion₂.mp hPS
  obtain ⟨D, _, _, g, hg, hchart⟩ := basic_exists_chart (k := k) C
  obtain ⟨Q, hQ⟩ := hchart.symm ▸ hPC
  have hQp : PrimeSpectrum.comap (g.comp f).toRingHom Q = algPoint p := by
    change PrimeSpectrum.comap f.toRingHom (PrimeSpectrum.comap g.toRingHom Q) = _
    rw [hQ, hP]
  obtain ⟨q', hq'⟩ := exists_comp_eq_of_comap_eq_ker (g.comp f) (hg.comp hft) p Q hQp
  refine ⟨q'.comp g, ?_, Set.mem_iUnion₂.mpr ⟨C, hCS, ?_⟩⟩
  · exact hq'
  · rw [← hchart, ← comap_algPoint]
    exact Set.mem_range_self (algPoint q')

end Erdos571Proof.Constructible

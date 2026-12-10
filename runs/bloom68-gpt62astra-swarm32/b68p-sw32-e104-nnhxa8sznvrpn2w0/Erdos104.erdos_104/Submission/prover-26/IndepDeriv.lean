import Mathlib

/-! # Prescribing a derivation on an algebraically independent family

In characteristic zero, any assignment of values to an algebraically independent
family in a field `L` is the restriction of a derivation of `L`. The index type
can be infinite and the prescribed values can be anywhere in `L`.
-/

open KaehlerDifferential

/-- An `R`-derivation of `S` with values in a `T`-module extends along a formally
étale map `S → T`. -/
theorem Derivation.exists_extension_of_formallyEtale {R S T M : Type*}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Algebra.FormallyEtale S T] [AddCommGroup M]
    [Module R M] [Module S M] [Module T M] [IsScalarTower R S M] [IsScalarTower S T M]
    [IsScalarTower R T M] (d : Derivation R S M) :
    ∃ D : Derivation R T M, ∀ s : S, D (algebraMap S T s) = d s := by
  let e := tensorKaehlerEquivOfFormallyEtale R S T
  let f := d.liftKaehlerDifferential.liftBaseChange T
  refine ⟨(f.comp e.symm.toLinearMap).compDer (KaehlerDifferential.D R T), fun s ↦ ?_⟩
  change f ((tensorKaehlerEquivOfFormallyEtale R S T).symm
    (KaehlerDifferential.D R T (algebraMap S T s))) = d s
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [f]

variable {K L J : Type*} [Field K] [Field L] [Algebra K L] {x : J → L}

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Prescribe values on an independent family when the rest of the extension
is separable algebraic over the rational function field it generates. -/
theorem AlgebraicIndependent.exists_derivation_of_isSeparable (hx : AlgebraicIndependent K x)
    [Algebra.IsSeparable (IntermediateField.adjoin K (Set.range x)) L] (g : J → L) :
    ∃ D : Derivation K L L, ∀ j, D (x j) = g j := by
  let P := MvPolynomial J K
  let A := Algebra.adjoin K (Set.range x)
  let F := IntermediateField.adjoin K (Set.range x)
  let : Algebra P L := (MvPolynomial.aeval (R := K) x).toRingHom.toAlgebra
  let : Algebra P F := ((algebraMap A F).comp hx.aevalEquiv.toRingEquiv.toRingHom).toAlgebra
  have : IsScalarTower K P L := IsScalarTower.of_algebraMap_eq fun c ↦
    ((MvPolynomial.aeval (R := K) x).commutes c).symm
  have : IsScalarTower P F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsFractionRing P F := IsFractionRing.of_ringEquiv_left hx.aevalEquiv.toRingEquiv
    (fun _ ↦ rfl)
  have : Algebra.FormallyEtale P F := .of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale F L := .of_isSeparable F L
  have : Algebra.FormallyEtale P L := .comp P F L
  let d : Derivation K P L := MvPolynomial.mkDerivation K g
  obtain ⟨D, hD⟩ := Derivation.exists_extension_of_formallyEtale (T := L) d
  refine ⟨D, fun j ↦ ?_⟩
  have h := hD (MvPolynomial.X j)
  change D (MvPolynomial.aeval x (MvPolynomial.X j : P)) = d (MvPolynomial.X j) at h
  rw [MvPolynomial.aeval_X] at h
  exact h.trans (MvPolynomial.mkDerivation_X (R := K) g j)

/-- Any prescribed values on an algebraically independent family extend to a
field derivation in characteristic zero. -/
theorem AlgebraicIndependent.exists_derivation [CharZero L] (hx : AlgebraicIndependent K x)
    (g : J → L) : ∃ D : Derivation K L L, ∀ j, D (x j) = g j := by
  classical
  obtain ⟨b, hsub, hb⟩ := exists_isTranscendenceBasis_superset hx.to_subtype_range
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range ((↑) : b → L))) L :=
    hb.isAlgebraic_field
  obtain ⟨D, hD⟩ := hb.1.exists_derivation_of_isSeparable
    (fun z : b ↦ Function.extend x g 0 z.val)
  exact ⟨D, fun j ↦ (hD ⟨x j, hsub ⟨j, rfl⟩⟩).trans (hx.injective.extend_apply g 0 j)⟩

/-- If a subspace contains all coordinatewise derivation velocities of `v`, then any
algebraically independent choice of coordinates has size at most its dimension. -/
theorem AlgebraicIndependent.card_le_finrank_of_derivation_mem [CharZero L] [Fintype J]
    {I : Type*} {v : I → L} {i : J → I} (hx : AlgebraicIndependent K (v ∘ i))
    (W : Submodule L (I → L)) [FiniteDimensional L W]
    (hW : ∀ D : Derivation K L L, (fun a ↦ D (v a)) ∈ W) :
    Fintype.card J ≤ Module.finrank L W := by
  let p : W →ₗ[L] (J → L) := (LinearMap.funLeft L L i).comp W.subtype
  have hp : Function.Surjective p := by
    intro g
    obtain ⟨D, hD⟩ := hx.exists_derivation g
    exact ⟨⟨_, hW D⟩, funext hD⟩
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_surjective hp

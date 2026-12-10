/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import FormalConjecturesUtil
import Submission.TC.FieldTheory.FunctionField.Basic

/-! # A reciprocal tangent covector at a separating parameter

Base change for differentials and the coordinate basis are adapted from
Tau Ceti's `Kaehler.FormallyEtale` and `FunctionField.Differential.Kaehler`.
-/

namespace Erdos104.NormalizedDerivative
open KaehlerDifferential Module Polynomial
open scoped IntermediateField nonZeroDivisors
noncomputable section
section
variable (R S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
/-- The `T`-basis of `Ω[T⁄R]` induced by an `S`-basis of `Ω[S⁄R]`, when `T` is formally étale
over `S`. Its vectors are the images of the given ones under `KaehlerDifferential.map`, as
recorded in `TauCeti.kaehlerBasisOfFormallyEtale_apply`. -/
private def kaehlerBasisOfFormallyEtale {ι : Type*} (b : Basis ι S Ω[S⁄R]) : Basis ι T Ω[T⁄R] :=
  (b.baseChange T).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T)

@[simp]
private theorem kaehlerBasisOfFormallyEtale_apply {ι : Type*} (b : Basis ι S Ω[S⁄R]) (i : ι) :
    kaehlerBasisOfFormallyEtale R S T b i = KaehlerDifferential.map R R S T (b i) := by
  simp [kaehlerBasisOfFormallyEtale, KaehlerDifferential.mapBaseChange_tmul]

end
variable (k : Type*) [Field k]

/-- `d X` is a basis of the module of Kähler differentials of the rational function field
`k(X)` over `k`. -/
private def kaehlerBasisRatFunc : Basis Unit (RatFunc k) Ω[RatFunc k⁄k] :=
  haveI : Algebra.FormallyEtale k[X] (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (k[X])⁰
  kaehlerBasisOfFormallyEtale k k[X] (RatFunc k)
    ((Basis.singleton Unit k[X]).map (KaehlerDifferential.polynomialEquiv k).symm)

@[simp]
private theorem kaehlerBasisRatFunc_apply (i : Unit) :
    kaehlerBasisRatFunc k i = D k (RatFunc k) RatFunc.X := by
  have : Algebra.FormallyEtale k[X] (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (k[X])⁰
  rw [kaehlerBasisRatFunc, kaehlerBasisOfFormallyEtale_apply]
  simp [KaehlerDifferential.map_D, RatFunc.algebraMap_X]

variable {k} {F : Type*} [Field F] [Algebra k F] {x : F}

/-- The differentials of `F` over `k` are free of rank one on `d x`, for `x` a separating
element. This is the whole content of the file; the public statements below are read off it. -/
private theorem exists_basis_unit_D (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] :
    ∃ b : Basis Unit F Ω[F⁄k], b () = D k F x := by
  -- Realize the rational function field inside `F` along `X ↦ x`, and let `F` carry the
  -- resulting `RatFunc k`-algebra structure; it is separable, hence formally étale.
  let e : RatFunc k ≃ₐ[k] k⟮x⟯ := RatFunc.algEquivOfTranscendental x hx
  let : Algebra (RatFunc k) F := (k⟮x⟯.val.comp e.toAlgHom).toRingHom.toAlgebra
  have halg (r : RatFunc k) : algebraMap (RatFunc k) F r = (e r : F) := rfl
  have hX : algebraMap (RatFunc k) F RatFunc.X = x := by
    rw [halg]; exact RatFunc.algEquivOfTranscendental_X x hx
  have : IsScalarTower k (RatFunc k) F :=
    .of_algebraMap_eq fun c ↦ ((k⟮x⟯.val.comp e.toAlgHom).commutes c).symm
  have : Algebra.IsSeparable (RatFunc k) F :=
    Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F)
      (by ext r; simp [halg])
  have : Algebra.FormallyEtale (RatFunc k) F := .of_isSeparable _ _
  refine ⟨kaehlerBasisOfFormallyEtale k (RatFunc k) F (kaehlerBasisRatFunc k), ?_⟩
  rw [kaehlerBasisOfFormallyEtale_apply, kaehlerBasisRatFunc_apply, KaehlerDifferential.map_D, hX]


/-- A single derivation normalized by `D x = 1`. In characteristic zero every
transcendental function on a curve is separating. -/
theorem exists_normalized [CharZero k] (hF : TauCeti.IsFunctionField k F)
    (hx : Transcendental k x) : ∃ d : Derivation k F F, d x = 1 := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let := hF.finiteDimensional_adjoin hx
  obtain ⟨b,hb⟩ := exists_basis_unit_D hx
  refine ⟨(b.coord ()).compDer (D k F), ?_⟩
  change b.repr (D k F x) () = 1
  rw [←hb]; simp

end
end Erdos104.NormalizedDerivative

import Submission.Proof.CarrierLiftTangent
import Submission.Proof.CarrierLiftUnramified
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # Transporting an actual marked point, not an unspecified root

The second point can be transported over the entire first unary field. The
irreducibility test is on the *vertical* equation of the component, not on the
residual secant quadratic. Gauss's lemma gives this test from irreducibility
after the indicated constant base change. -/
namespace Audit104.CarrierLift
noncomputable section
open Polynomial IntermediateField RectangleIncidence
variable {k A L E : Type*} [Field k] [Field A] [Field L] [Field E]
  [Algebra k A] [Algebra k L] [Algebra k E]

def vertical {R : Type*} [CommRing R] [Algebra k R] (F : Bivar k) (t : R) : R[X] := val₂ F (C t) X

theorem vertical_map {R S : Type*} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (j : R →ₐ[k] S) (F : Bivar k) (t : R) : (vertical F t).map j.toRingHom = vertical F (j t) := by
  simpa [vertical] using val₂_map (Polynomial.mapAlgHom j) F (C t) X

theorem vertical_eval {R : Type*} [CommRing R] [Algebra k R] (F : Bivar k) (x y : R) :
    (vertical F x).eval y = val₂ F x y := by
  simpa [vertical,Polynomial.aeval_def] using val₂_map ((aeval y : R[X] →ₐ[R] R).restrictScalars k) F (C x) X

theorem derivative_vertical {R : Type*} [CommRing R] [Algebra k R] (F : Bivar k) (x : R) :
    (vertical F x).derivative = vertical (Fy F) x := by
  have h := chain₂ ((derivative' (R := R)).restrictScalars k) F (C x) X
  change (vertical F x).derivative = _ * derivative (C x) + _ * derivative X at h
  simpa [vertical] using h

variable [Algebra A L] [IsScalarTower k A L]

/-- Generic vertical polynomial over the rational function field, transferred to
`A(t)`. It suffices that the bivariate polynomial be irreducible over `A` and
have positive ordinate degree. No linear disjointness of a compositum is input. -/
theorem irreducible_vertical (F : Bivar k) {t : L} (ht : Transcendental A t)
    (irr : Irreducible (vertical F (X : A[X]))) (hd : (vertical F (X : A[X])).natDegree ≠ 0) :
    Irreducible (vertical F (AdjoinSimple.gen A t)) := by
  let e := RatFunc.algEquivOfTranscendental t ht
  have ir := ((irr.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map (K := RatFunc A)).mp irr
  let j := IsScalarTower.toAlgHom k A[X] (RatFunc A)
  change Irreducible ((vertical F (X : A[X])).map j.toRingHom) at ir
  rw [vertical_map] at ir
  have er : Irreducible ((Polynomial.mapEquiv e.toRingEquiv) (vertical F (j X))) := by rwa [MulEquiv.irreducible_iff]
  change Irreducible ((vertical F _).map (e.restrictScalars k).toAlgHom.toRingHom) at er
  rw [vertical_map] at er
  convert er using 2
  exact Subtype.ext (RatFunc.algEquivOfTranscendental_X t ht).symm

/-- An embedding of the *whole source* with the abscissa and ordinate prescribed
simultaneously. Only the two abscissae must be transcendental over `A`. -/
theorem embed_pin [Algebra A E] [IsScalarTower k A E] [IsAlgClosed E]
    (F : Bivar k) {x y : L} (hx : Transcendental A x) [Algebra.IsAlgebraic A⟮x⟯ L]
    (irr : Irreducible (vertical F (AdjoinSimple.gen A x))) (xy : val₂ F x y = 0)
    {u v : E} (hu : Transcendental A u) (uv : val₂ F u v = 0) : ∃ f : L →ₐ[A] E, f x = u ∧ f y = v := by
  let B := A⟮x⟯; let X₀ := AdjoinSimple.gen A x
  let e := (RatFunc.algEquivOfTranscendental x hx).symm.trans (RatFunc.algEquivOfTranscendental u hu)
  let j : B →ₐ[A] E := A⟮u⟯.val.comp e.toAlgHom
  have jx : j X₀ = u := by
    change (RatFunc.algEquivOfTranscendental u hu ((RatFunc.algEquivOfTranscendental x hx).symm X₀) : E) = u
    have xx : RatFunc.algEquivOfTranscendental x hx RatFunc.X = X₀ := Subtype.ext (RatFunc.algEquivOfTranscendental_X ..)
    rw [← xx,AlgEquiv.symm_apply_apply]; exact RatFunc.algEquivOfTranscendental_X ..
  let : Algebra B E := j.toRingHom.toAlgebra
  have : IsScalarTower A B E := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  let P := vertical F X₀
  have e₁ : aeval y P = 0 := by
    rw [← eval_map_algebraMap]; change ((vertical F X₀).map (B.val.restrictScalars k).toRingHom).eval y = 0
    rw [vertical_map,vertical_eval]; exact xy
  have e₂ : aeval v P = 0 := by
    rw [← eval_map_algebraMap]; change ((vertical F X₀).map (j.restrictScalars k).toRingHom).eval v = 0
    rw [vertical_map,vertical_eval]; exact jx ▸ uv
  obtain ⟨f,hf⟩ := exists_algHom_of_splits_of_aeval (F := B) (E := L) (K := E) (x := y)
    (fun a ↦ ⟨(Algebra.IsAlgebraic.isAlgebraic (R := A⟮x⟯) a).isIntegral, IsAlgClosed.splits _⟩)
    (y := v) (by rw [← minpoly.eq_of_irreducible irr e₁,map_mul,e₂,zero_mul])
  exact ⟨f.restrictScalars A,(f.commutes X₀).trans jx,hf⟩

omit [Algebra k A] [Algebra A L] [IsScalarTower k A L] in
/-- Algebraic exchange in a unary field. -/
theorem pure_eq_of_mem [CharZero L] {x y : L} (hy : Transcendental k y) (he : y ∈ acl k {x}) :
    acl k {y} = acl k {x} := by
  apply le_antisymm (acl_le (by simpa using he)) (acl_le (Set.singleton_subset_iff.mpr ?_))
  by_contra hn
  let B := k⟮y⟯; let Y := AdjoinSimple.gen k y
  have hy' : Transcendental k Y := fun h ↦ hy (h.algHom B.val)
  obtain ⟨d,hd⟩ := Nonstationary.exists_derivation_one hy'
  obtain ⟨p,hp,hx⟩ := JetDeform.extend_killing d (show Transcendental B x from fun h ↦ hn (mem_acl.mpr h))
  have py : p y = 1 := (hp Y).trans (by rw [hd,map_one])
  exact one_ne_zero (py.symm.trans (stationary p (s := {x}) (by simpa using hx) he))
end
end Audit104.CarrierLift

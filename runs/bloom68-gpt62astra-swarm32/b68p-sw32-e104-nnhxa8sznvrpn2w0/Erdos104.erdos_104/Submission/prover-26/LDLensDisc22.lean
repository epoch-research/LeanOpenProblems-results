import Submission.RelativeRank104

/-! # The split lens discriminant in a linearly disjoint compositum -/

namespace Erdos104.LDLensDisc

open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin

universe u
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

/-- Squared split separation, with both points included into the compositum. -/
noncomputable abbrev separation (A M : IntermediateField k E) (a : A × A) (c : M × M) :
    ↥(A ⊔ M) :=
  let l : A →ₐ[k] ↥(A ⊔ M) := IntermediateField.inclusion le_sup_left
  let r : M →ₐ[k] ↥(A ⊔ M) := IntermediateField.inclusion le_sup_right
  (l a.1 - r c.1) * (l a.2 - r c.2)

@[simp] theorem coe_separation (A M : IntermediateField k E) (a : A × A) (c : M × M) :
    (separation A M a c : E) = ((a.1 : E) - c.1) * ((a.2 : E) - c.2) := rfl

/-- A square in the generic tensor fraction field would make the second column coordinate
rational in the first, contradicting independence. -/
theorem tensorDisc_not_isSquare {F G K : Type u} [Field F] [Field G] [Field K]
    [Algebra k F] [Algebra k G] [CharZero k] [IsAlgClosed k] [FinTrdeg k F]
    [Algebra (F ⊗[k] G) K] [IsFractionRing (F ⊗[k] G) K]
    (a : F × F) (c : G × G) (ha : Transcendental k a.1) (hc : AlgebraicIndependent k ![c.1, c.2]) :
    ¬ IsSquare (algebraMap (F ⊗[k] G) K (MixedTaylor.tensorDisc a c)) := by
  intro hs
  have hc₁ : Transcendental k c.1 := hc.transcendental 0
  obtain ⟨r, _, hr⟩ := FiberDescent.common_rat_of_lens_square a c ha hc₁ hs
  let f := FiberDescent.atTrans hc₁
  let : Algebra (RatFunc k) G := f.toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) G := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have hX : algebraMap (RatFunc k) G RatFunc.X = c.1 := FiberDescent.atTrans_X hc₁
  apply FiberDescent.relative_trans_second hc hX
  exact hr ▸ isAlgebraic_algebraMap (A := G) r

/-- The lens discriminant is not a square in the *actual* compositum.  In particular, the
column field can contain other elements besides the two coordinates of `c`. -/
theorem not_square (A M : IntermediateField k E) (h : A.LinearDisjoint M)
    [CharZero k] [IsAlgClosed k] [FinTrdeg k A] (a : A × A) (c : M × M)
    (ha : Transcendental k a.1) (hc : AlgebraicIndependent k ![c.1, c.2]) :
    ¬ IsSquare (separation A M a c * (separation A M a c - 4)) := by
  let S : Set E := (A : Set E) ∪ (M : Set E)
  let P := Algebra.adjoin k S
  let J := IntermediateField.adjoin k S
  have eqP : A.toSubalgebra ⊔ M.toSubalgebra = P := by
    change _ = Algebra.adjoin k ((A.toSubalgebra : Set E) ∪ (M.toSubalgebra : Set E))
    rw [Algebra.adjoin_union, Algebra.adjoin_eq, Algebra.adjoin_eq]
  let e : A ⊗[k] M ≃ₐ[k] P := (IntermediateField.linearDisjoint_iff'.mp h).mulMap.trans
    (Subalgebra.equivOfEq _ _ eqP)
  let alg : Algebra (A ⊗[k] M) J := ((algebraMap P J).comp e.toRingEquiv.toRingHom).toAlgebra
  have : IsFractionRing (A ⊗[k] M) J := IsFractionRing.of_ringEquiv_left e.toRingEquiv fun _ ↦ rfl
  let l : A →ₐ[k] J := IntermediateField.inclusion le_sup_left
  let r : M →ₐ[k] J := IntermediateField.inclusion le_sup_right
  have hl (x : A) :
      alg.algebraMap ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] M) x) = l x := by
    apply Subtype.ext
    change (x : E) * (1 : E) = (x : E)
    exact mul_one _
  have hr (y : M) :
      alg.algebraMap ((Algebra.TensorProduct.includeRight : M →ₐ[k] A ⊗[k] M) y) = r y := by
    apply Subtype.ext
    change (1 : E) * (y : E) = (y : E)
    exact one_mul _
  have hn := tensorDisc_not_isSquare (k := k) (F := A) (G := M) (K := J) a c ha hc
  simpa only [MixedTaylor.tensorDisc, MixedTaylor.tensorSeparation, map_mul, map_sub, map_ofNat,
    hl, hr] using hn

end Erdos104.LDLensDisc

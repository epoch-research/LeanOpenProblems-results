import Mathlib

/-! # Amalgamation matching two free tuples in fields

The ambient fields may have any dimension over their marked scalar or
vector coordinates. No algebraicity or finite generation is assumed.
-/

open Algebra TensorProduct

namespace Erdos104.TupleAmalgam

noncomputable section

universe u v w r

/-- A freely varying tuple records a copy of the formal rational function
field. Two such tuples can be identified, without losing either of the
ambient field embeddings. -/
theorem exists_identify {k : Type u} {F : Type v} {G : Type w} [Field k] [Field F] [Field G]
    [Algebra k F] [Algebra k G] {ι : Type r} {x : ι → F} {y : ι → G}
    (hx : AlgebraicIndependent k x) (hy : AlgebraicIndependent k y) :
    ∃ (L : Type (max v w)) (_ : Field L) (_ : Algebra k L) (φ : F →ₐ[k] L) (ψ : G →ₐ[k] L),
      ∀ i, φ (x i) = ψ (y i) := by
  let P := MvPolynomial ι k
  let D := FractionRing P
  let φ : D →ₐ[k] F := (IntermediateField.adjoin k _).val.comp hx.aevalEquivField.toAlgHom
  let ψ : D →ₐ[k] G := (IntermediateField.adjoin k _).val.comp hy.aevalEquivField.toAlgHom
  let _ : Algebra D F := φ.toRingHom.toAlgebra
  let _ : Algebra D G := ψ.toRingHom.toAlgebra
  let _ : IsScalarTower k D F := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  let _ : IsScalarTower k D G := IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
  let z (i : ι) : D := algebraMap P D (MvPolynomial.X i)
  have hf (i : ι) : algebraMap D F (z i) = x i := by
    exact (hx.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X i)).trans (by simp)
  have hg (i : ι) : algebraMap D G (z i) = y i := by
    exact (hy.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X i)).trans (by simp)
  let R := F ⊗[D] G
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let L := R ⧸ I
  let _ : Field L := Ideal.Quotient.field I
  let c₁ : F →ₐ[D] L := (Ideal.Quotient.mkₐ D I).comp Algebra.TensorProduct.includeLeft
  let c₂ : G →ₐ[D] L := (Ideal.Quotient.mkₐ D I).comp Algebra.TensorProduct.includeRight
  let _ : IsScalarTower k D L := inferInstance
  exact ⟨L,inferInstance,inferInstance,c₁.restrictScalars k,c₂.restrictScalars k, fun i =>
    (congrArg c₁ (hf i).symm).trans <| (c₁.commutes _).trans <|
    (c₂.commutes _).symm.trans (congrArg c₂ (hg i))⟩

end
end Erdos104.TupleAmalgam

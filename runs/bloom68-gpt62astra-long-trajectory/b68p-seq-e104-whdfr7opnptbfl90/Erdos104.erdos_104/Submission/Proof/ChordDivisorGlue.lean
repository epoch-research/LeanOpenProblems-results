import Submission.Proof.ChordDivisorTensor
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! # Gluing prescribed maps on the actual compositum

Use the fraction field of the separate tensor product only as an intermediate
model. The resulting map has domain `A ⊔ B` inside the given ambient field. -/
namespace Audit104.ChordDivisor
noncomputable section
open IntermediateField
open scoped TensorProduct

variable {k Ω E : Type*} [Field k] [Field Ω] [Field E] [Algebra k Ω] [Algebra k E]
variable (A B : IntermediateField k Ω)

abbrev left : A →ₐ[k] ↥(A ⊔ B) := inclusion le_sup_left
abbrev right : B →ₐ[k] ↥(A ⊔ B) := inclusion le_sup_right

/-- The exact independence test for a nonstandard scalar embedding. -/
abbrev Apart {L : Type*} [Field L] [Algebra k L] (a : L →ₐ[k] E) (z : E) : Prop :=
  letI := a.toRingHom.toAlgebra
  Transcendental L z

/-- Independence on the original fields. This can be established once using
one parameter, and used in charts for completely different parameters. -/
def Separate : Prop := Function.Injective
  (Algebra.TensorProduct.lift A.val B.val (fun _ _ ↦ .all ..))

theorem separate_of_parameter [IsAlgClosed k] [CharZero k] {t : B} (ht : Parameter k t)
    (h : Transcendental A (t : Ω)) : Separate A B := tensor_injective ht B.val h

private theorem glue_model {R : Type*} [CommRing R] [Algebra k R]
    (g : R →ₐ[k] Ω) (hg : Function.Injective g) (g' : R →ₐ[k] E) (hg' : Function.Injective g')
    (u : A → R) (v : B → R) (hu : ∀ x, g (u x) = (x : Ω)) (hv : ∀ x, g (v x) = (x : Ω)) :
    ∃ f : ↥(A ⊔ B) →ₐ[k] E, (∀ x, f (left A B x) = g' (u x)) ∧
      (∀ y, f (right A B y) = g' (v y)) := by
  have : IsDomain R := hg.isDomain g.toRingHom
  let F := FractionRing R
  let H : F →ₐ[k] Ω := IsFractionRing.liftAlgHom (g := g) hg
  have hH (r : R) : H (algebraMap R F r) = g r := IsFractionRing.lift_algebraMap (g := g.toRingHom) hg r
  let e : F ≃ₐ[k] H.fieldRange := AlgEquiv.ofInjectiveField H
  have hu' (x : A) := (hH (u x)).trans (hu x)
  have hv' (x : B) := (hH (v x)).trans (hv x)
  have hle : A ⊔ B ≤ H.fieldRange := sup_le (fun x hx ↦ ⟨_,hu' ⟨x,hx⟩⟩)
    (fun x hx ↦ ⟨_,hv' ⟨x,hx⟩⟩)
  let lift := e.symm.toAlgHom.comp (inclusion hle)
  have hl (x : A) : lift (left A B x) = algebraMap R F (u x) := by
    apply e.injective; change e (e.symm _) = _; rw [e.apply_symm_apply]
    exact Subtype.ext (hu' x).symm
  have hr (x : B) : lift (right A B x) = algebraMap R F (v x) := by
    apply e.injective; change e (e.symm _) = _; rw [e.apply_symm_apply]
    exact Subtype.ext (hv' x).symm
  let H' : F →ₐ[k] E := IsFractionRing.liftAlgHom (g := g') hg'
  have hH' (r : R) : H' (algebraMap R F r) = g' r := IsFractionRing.lift_algebraMap (g := g'.toRingHom) hg' r
  exact ⟨H'.comp lift,fun x ↦ by simp only [AlgHom.comp_apply, hl, hH'],
    fun x ↦ by simp only [AlgHom.comp_apply, hr, hH']⟩

theorem glue [IsAlgClosed k] [CharZero k] {t : B} (ht : Parameter k t)
    (hsrc : Separate A B) (a : A →ₐ[k] E) (b : B →ₐ[k] E) (hdst : Apart a (b t)) :
    ∃ f : ↥(A ⊔ B) →ₐ[k] E, (∀ x, f (left A B x) = a x) ∧ (∀ y, f (right A B y) = b y) := by
  let _ : Algebra A E := a.toRingHom.toAlgebra
  have : IsScalarTower k A E := .of_algebraMap_eq fun x ↦ (a.commutes x).symm
  let g := Algebra.TensorProduct.lift A.val B.val (fun _ _ ↦ .all ..)
  let g' := Algebra.TensorProduct.lift a b (fun _ _ ↦ .all ..)
  have hg' : Function.Injective g' := tensor_injective ht b hdst
  obtain ⟨f,hf,hf'⟩ := glue_model A B g hsrc g' hg'
    (fun x ↦ x ⊗ₜ[k] (1 : B)) (fun y ↦ (1 : A) ⊗ₜ[k] y) (by simp [g]) (by simp [g])
  exact ⟨f,fun x ↦ by simpa [g'] using hf x,fun y ↦ by simpa [g'] using hf' y⟩

end
end Audit104.ChordDivisor

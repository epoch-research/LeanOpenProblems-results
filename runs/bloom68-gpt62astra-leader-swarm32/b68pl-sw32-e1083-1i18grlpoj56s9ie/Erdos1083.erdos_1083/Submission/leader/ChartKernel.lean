import Submission.MixedClassification

/-! # Transport of generic-point fields under a change of affine variables -/

noncomputable section
namespace Erdos1083.MixedFrameField
open MvPolynomial Set
variable {E L σ : Type*} [Field E] [Field L] [Algebra E L]

/-- Coordinates after a polynomial automorphism in the *same ambient field*. -/
def transported (x : σ → L) (f : MvPolynomial σ E →ₐ[E] MvPolynomial σ E) : σ → L :=
  fun i => aeval x (f (X i))

theorem aeval_transported (x : σ → L) (f : MvPolynomial σ E →ₐ[E] MvPolynomial σ E) :
    aeval (transported x f) = (aeval x).comp f := by
  ext i
  simp [transported]

/-- A quotient-chart equation over `E` pulls back to precisely the given ideal, not just some
prime containing it. This equality is essential for linear disjointness of point and frame. -/
theorem ker_transported (x : σ → L) (f : MvPolynomial σ E →ₐ[E] MvPolynomial σ E)
    (hf : Function.Bijective f) (I P : Ideal (MvPolynomial σ E))
    (hx : RingHom.ker (aeval (R:=E) x).toRingHom = P) (hP : I.map f.toRingHom = P) :
    RingHom.ker (aeval (R:=E) (transported x f)).toRingHom = I := by
  ext p; rw [RingHom.mem_ker,aeval_transported]
  change aeval (R:=E) x (f p) = 0 ↔ _
  change f p ∈ RingHom.ker (aeval (R:=E) x).toRingHom ↔ _
  rw [hx,←hP,Ideal.mem_map_iff_of_surjective f.toRingHom hf.2]
  exact ⟨fun ⟨q,hq,he⟩ => hf.1 he ▸ hq, fun hp => ⟨p,hp,rfl⟩⟩

/-- Both tuples generate the same coordinate ring, hence the same field of fractions. -/
theorem adjoin_transported (x : σ → L) (f : MvPolynomial σ E →ₐ[E] MvPolynomial σ E)
    (hf : Function.Surjective f) :
    IntermediateField.adjoin E (range (transported x f)) = IntermediateField.adjoin E (range x) := by
  have hmem (g : σ → L) (p : MvPolynomial σ E) : aeval g p ∈ IntermediateField.adjoin E (range g) := by
    apply IntermediateField.algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p,rfl⟩
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr <;> rintro _ ⟨i,rfl⟩
  · exact hmem x (f (X i))
  · obtain ⟨p,hp⟩ := hf (X i)
    have hh := hmem (transported x f) p
    rw [aeval_transported,AlgHom.comp_apply,hp,aeval_X] at hh
    exact hh

end Erdos1083.MixedFrameField

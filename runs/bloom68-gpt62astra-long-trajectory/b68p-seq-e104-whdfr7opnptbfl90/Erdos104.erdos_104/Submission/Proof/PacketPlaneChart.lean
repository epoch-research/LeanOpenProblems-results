import Submission.Proof.PacketPlaneFields

/-! # Stacked embeddings on a packet with higher dimensional marginals
First embed the separate marginal sheets in a coefficient field. Only the
remaining right parameters must be free over the frozen left image. Then
move the distinguished right parameter by exactly one uniformizer. -/
namespace Audit104.PacketPlane
noncomputable section
open IntermediateField ChordDivisor PowerSeries Set
open scoped PowerSeries LaurentSeries TensorProduct
variable {k Ω K : Type*} [Field k] [Field Ω] [Field K] [Algebra k Ω] [Algebra k K]
variable {P Q : IntermediateField k Ω}
private theorem glue_model (A B : IntermediateField k Ω) {E : Type*} [Field E] [Algebra k E] {R : Type*} [CommRing R] [Algebra k R]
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

private theorem glue_free {E : Type*} [Field E] [Algebra k E] [IsAlgClosed k] [CharZero k]
    {ι : Type*} {v : ι → Q} (hb : IsTranscendenceBasis k v) (ind : PairFree P Q)
    (a : P →ₐ[k] E) (b : Q →ₐ[k] E) (free : letI := a.toRingHom.toAlgebra; AlgebraicIndependent P (b ∘ v)) :
    ∃ f : ↥(P ⊔ Q) →ₐ[k] E, (∀ x, f (left P Q x) = a x) ∧ (∀ y, f (right P Q y) = b y) := by
  let _ := a.toRingHom.toAlgebra
  have : IsScalarTower k P E := .of_algebraMap_eq fun x ↦ (a.commutes x).symm
  let l := Algebra.TensorProduct.lift P.val Q.val (fun _ _ ↦ .all ..)
  let l' := Algebra.TensorProduct.lift a b (fun _ _ ↦ .all ..)
  obtain ⟨f,hf,hf'⟩ := glue_model P Q l (PairFree.separate P Q ind) l' (tensor_free hb b free)
    (fun x ↦ x ⊗ₜ[k] (1 : Q)) (fun y ↦ (1 : P) ⊗ₜ[k] y) (by simp [l]) (by simp [l])
  exact ⟨f,fun x ↦ by simpa [l'] using hf x,fun y ↦ by simpa [l'] using hf' y⟩

/-- Adjoin one new independent scalar over *all* coefficients. -/
theorem free_line {E : Type*} [Field E] [Algebra k E] {ι : Type*} {v : ι → K}
    (a : P →ₐ[k] K) (c : K →ₐ[k] E) (hv : letI := a.toRingHom.toAlgebra; AlgebraicIndependent P v)
    {z : E} (hz : Apart c z) : letI := (c.comp a).toRingHom.toAlgebra
    AlgebraicIndependent P (fun o : Option ι ↦ o.elim z (c ∘ v)) := by
  let _ := a.toRingHom.toAlgebra
  let _ := c.toRingHom.toAlgebra
  let _ := (c.comp a).toRingHom.toAlgebra
  have : IsScalarTower P K E := .of_algebraMap_eq' rfl
  exact (algebraicIndependent_equiv' ((Equiv.optionEquivSumPUnit ι).trans (Equiv.sumComm ..))
    (f := Sum.elim (fun _ : Unit ↦ z) (c ∘ v))
    (g := fun o : Option ι ↦ o.elim z (c ∘ v)) (funext fun o ↦ by cases o <;> rfl)).2
    (hv.sumElim_comp (algebraicIndependent_unique_type_iff.mpr hz))

/-- Construct the chart on the **original** full compositum. The coefficient
embeddings need not be compatible on that compositum. -/
theorem stacked_chart [IsAlgClosed k] [CharZero k] {t : Q} {ι : Type*} {v : ι → Q}
    (hb : IsTranscendenceBasis k (fun o : Option ι ↦ o.elim t v))
    (ind : PairFree P Q) (a : P →ₐ[k] K) (b : Q →ₐ[k] K)
    (extra : letI := a.toRingHom.toAlgebra; AlgebraicIndependent P (b ∘ v)) :
    Nonempty (Chart P Q a b t) := by
  classical
  have := Algebra.charZero_of_charZero k Q
  let R := adjoin k (range v)
  have ht : Transcendental R t := transcendental_adjoin_iff.mpr (AlgebraicIndependent.option_iff.mp hb.1).2
  obtain ⟨D,hD⟩ := Nonstationary.exists_derivation_one ht
  let d := D.restrictScalars k
  have dv (i) : d (v i) = 0 := D.map_algebraMap (r := (⟨_,subset_adjoin k _ ⟨i,rfl⟩⟩ : R))
  obtain ⟨g,hg,fit⟩ := SliceLine.exists_line_lift _ hb (AlgHom.id k Q) b d
  have line : g t = C (b t)+X := by simpa [SliceLine.linearSeries,d,hD] using hg none
  have consts (i) : g (v i) = C (b (v i)) := by simpa [SliceLine.linearSeries,dv] using hg (some i)
  let a' := frozen a
  let b' := (asLaurent (k := k)).comp g
  have H := free_line a (frozen (AlgHom.id k K)) extra (apart_line (AlgHom.id k K) (b t))
  have he : b' ∘ (fun o : Option ι ↦ o.elim t v) = (fun o : Option ι ↦ o.elim
      ((C (b t)+X : K⟦X⟧) : K⸨X⸩) ((frozen (AlgHom.id k K)) ∘ b ∘ v)) := by
    funext o; cases o with
    | none => change ((g t : K⟦X⟧) : K⸨X⸩) = _; rw [line]; rfl
    | some i => change ((g (v i) : K⟦X⟧) : K⸨X⸩) = _; rw [consts]; rfl
  obtain ⟨f,hf,hf'⟩ := glue_free hb ind a' b' (he ▸ H)
  refine ⟨⟨f,g,hf,hf',
    line,fun y ↦ ?_,d,hD,fun y ↦ ?_⟩⟩
  · simpa [coeff_zero_eq_constantCoeff,SliceLine.linearSeries,sub_eq_zero] using
      ((SliceLine.mem_jetIdeal_iff _).mp (fit y)).1
  · simpa [SliceLine.linearSeries,coeff_C,sub_eq_zero] using
      ((SliceLine.mem_jetIdeal_iff _).mp (fit y)).2

end
end Audit104.PacketPlane

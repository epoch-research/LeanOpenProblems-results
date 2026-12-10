import FormalConjecturesUtil

/-!
# Descent of a value common to field embeddings

If two elements of extensions of a characteristic-zero field agree under
every joint realization of their respective fields, both are images of one
base element.  The extensions themselves can be transcendental.
-/

open IntermediateField
open scoped TensorProduct

namespace Erdos104.FieldCoincidence

universe u

variable {F A B : Type u} [Field F] [Field A] [Field B]

/-- Any two field embeddings have a common overfield commuting on the source,
without finite generation or algebraicity. -/
theorem amalgam (α : F →+* A) (β : F →+* B) :
    ∃ (L : Type u) (_ : Field L) (f : A →+* L) (g : B →+* L), ∀ c, f (α c) = g (β c) := by
  classical
  let := α.toAlgebra
  let := β.toAlgebra
  obtain ⟨m,hm⟩ := Ideal.exists_maximal (A ⊗[F] B)
  let := hm
  let := Ideal.Quotient.field m
  let f : A →ₐ[F] A ⊗[F] B := Algebra.TensorProduct.includeLeft
  let g : B →ₐ[F] A ⊗[F] B := Algebra.TensorProduct.includeRight
  refine ⟨_, inferInstance, (Ideal.Quotient.mk m).comp f.toRingHom,
    (Ideal.Quotient.mk m).comp g.toRingHom, fun c ↦ ?_⟩
  exact congrArg (Ideal.Quotient.mk m) ((f.commutes c).trans (g.commutes c).symm)

variable [Algebra F A] [Algebra F B]

/-- Common value under all pairs of embeddings commuting on `F`. -/
def Agree (F : Type u) [Field F] [Algebra F A] [Algebra F B] (a : A) (b : B) : Prop :=
  ∀ (L : Type u) [Field L] (f : A →+* L) (g : B →+* L),
    (∀ c, f (algebraMap F A c) = g (algebraMap F B c)) → f a = g b

/-- We can test any embedding of the singly generated left subfield, even when
it does not extend into the chosen codomain itself. -/
theorem restrict_left {a : A} {b : B} (h : Agree F a b) : Agree F (AdjoinSimple.gen F a) b := by
  intro L _ f g hbase
  let I := F⟮a⟯
  obtain ⟨K,_,i,j,hij⟩ := amalgam f I.val.toRingHom
  apply i.injective
  have hb (c : F) : j (algebraMap F A c) = (i.comp g) (algebraMap F B c) := by
    calc _ = i (f (algebraMap F I c)) := (hij (algebraMap F I c)).symm
         _ = _ := congrArg i (hbase c)
  exact (hij (AdjoinSimple.gen F a)).trans (h K j (i.comp g) hb)

/-- A convenient evaluation map for a transcendental rational parameter. -/
noncomputable def atTrans {F K : Type*} [Field F] [Field K] [Algebra F K] {z : K}
    (hz : Transcendental F z) : RatFunc F →ₐ[F] K :=
  F⟮z⟯.val.comp (RatFunc.algEquivOfTranscendental z hz).toAlgHom

@[simp] lemma atTrans_X {F K : Type*} [Field F] [Field K] [Algebra F K] {z : K}
    (hz : Transcendental F z) : atTrans hz RatFunc.X = z := RatFunc.algEquivOfTranscendental_X ..

variable (F) in
/-- Any two elements agreeing under all joint realizations over `F` descend
simultaneously to `F` (in characteristic zero). -/
theorem descend [CharZero F] (a : A) (b : B) (h : Agree F a b) :
    ∃ c : F, algebraMap F A c = a ∧ algebraMap F B c = b := by
  classical
  let I := F⟮a⟯
  let x := AdjoinSimple.gen F a
  have hs := restrict_left h
  have tr : IsAlgebraic F a := by
    by_contra ht
    change Transcendental F a at ht
    let X : RatFunc B := RatFunc.X
    have hX : Transcendental B X := RatFunc.transcendental_X
    let f : I →ₐ[F] RatFunc B := (atTrans (hX.of_tower_top F)).comp
      (RatFunc.algEquivOfTranscendental a ht).symm.toAlgHom
    have he : f x = algebraMap B (RatFunc B) b := hs _ f.toRingHom (algebraMap B (RatFunc B))
      (fun c ↦ (f.commutes c).trans ((IsScalarTower.algebraMap_apply F B (RatFunc B) c)))
    have hf : f x = X := by
      change atTrans _ ((RatFunc.algEquivOfTranscendental a ht).symm (AdjoinSimple.gen F a)) = X
      rw [RatFunc.algEquivOfTranscendental_symm_gen,atTrans_X]
    rw [hf] at he
    exact hX (he ▸ isAlgebraic_algebraMap _)
  let L := AlgebraicClosure B
  have hu : Subsingleton (I →ₐ[F] L) := ⟨fun f g ↦ by
    apply adjoin_algHom_ext F
    intro t ht
    obtain rfl : t = a := ht
    have hf : f x = algebraMap B L b := hs _ f.toRingHom (algebraMap B L)
      (fun c ↦ (f.commutes c).trans (IsScalarTower.algebraMap_apply F B L c))
    have hg : g x = algebraMap B L b := hs _ g.toRingHom (algebraMap B L)
      (fun c ↦ (g.commutes c).trans (IsScalarTower.algebraMap_apply F B L c))
    exact hf.trans hg.symm⟩
  have : FiniteDimensional F I := adjoin.finiteDimensional tr.isIntegral
  have : Algebra.IsAlgebraic F I := Algebra.IsAlgebraic.of_finite F I
  have hh : Nonempty (I →ₐ[F] L) := ⟨IsAlgClosed.lift⟩
  have hn := Nat.card_eq_one_iff_unique.mpr ⟨hu,hh⟩
  have hd : (minpoly F a).natDegree = 1 := by
    rw [← card_algHom_adjoin_integral (K:=L) F tr.isIntegral _ (IsAlgClosed.splits _)]
    · exact hn
    · exact (minpoly.irreducible tr.isIntegral).separable
  obtain ⟨c,hc⟩ := minpoly.natDegree_eq_one_iff.mp hd
  obtain ⟨K,_,f,g,hbase⟩ := amalgam (algebraMap F A) (algebraMap F B)
  refine ⟨c,hc,g.injective ?_⟩
  exact (hbase c).symm.trans ((congrArg f hc).trans (h K f g hbase))

end Erdos104.FieldCoincidence

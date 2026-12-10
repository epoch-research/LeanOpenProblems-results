import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Tactic.FinCases

/-!
# Extending a generic pair of field embeddings

`Erdos104.IndependentLift.exists_lift_of_independent` extends *both* prescribed embeddings of
one-variable function fields to an embedding of an algebraic extension of their compositum.
The parameters must be algebraically independent in each realization. Neither characteristic zero
nor finiteness over the one-parameter fields is needed.

There are three steps:

* Over an algebraically closed field the tensor product of domains is a domain. To test a product
  of two nonzero tensors, specialize a finitely generated coefficient algebra at a `k`-point
  where a nonzero coefficient of each tensor stays nonzero.
* In a generic realization the tensor product map is injective: it is injective on the parameter
  algebra by independence, and the tensor product is algebraic over that algebra.
* Both composita thus realize the *same* fraction field, compatibly with the two injections. The
  embedding of the source compositum extends since `E` is algebraic over it and `Ω` is closed.
-/

open scoped TensorProduct IntermediateField
open Algebra.TensorProduct

namespace Erdos104.IndependentLift

variable {k : Type*} [Field k]

section TensorDomain

/-- A nonzero element of an affine domain over `k` survives at some `k`-point. -/
private lemma exists_specialization [IsAlgClosed k] {A : Type*} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] {a : A} (ha : a ≠ 0) :
    ∃ f : A →ₐ[k] k, f a ≠ 0 := by
  have hJ : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have h : a ∉ (⊥ : Ideal A).jacobson := by
    rwa [isJacobsonRing_iff_prime_eq.mp hJ _ Ideal.isPrime_bot, Ideal.mem_bot]
  simp only [Ideal.jacobson, Ideal.mem_sInf, Set.mem_ofPred_eq, bot_le, true_and] at h
  push Not at h
  obtain ⟨m, hm, ham⟩ := h
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let f : (A ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  exact ⟨f.comp (Ideal.Quotient.mkₐ k m),
    (map_ne_zero f).mpr (mt Ideal.Quotient.eq_zero_iff_mem.mp ham)⟩

/-- In a `k`-basis of `L`, specialization acts on the `A`-valued coordinates of a tensor. -/
private lemma coord_specialize {L A ι : Type*} [CommRing L] [Algebra k L]
    [CommRing A] [Algebra k A] [DecidableEq ι] (b : Module.Basis ι k L)
    (f : A →ₐ[k] k) (t : L ⊗[k] A) (i : ι) :
    b.repr (productMap (AlgHom.id k L) ((Algebra.ofId k L).comp f) t) i =
      f (TensorProduct.equivFinsuppOfBasisLeft b t i) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul l a =>
    simp only [productMap_apply_tmul, AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
    rw [mul_comm, ← Algebra.smul_def, map_smul]
    simp [mul_comm, smul_eq_mul]
  | add x y hx hy => simp [hx, hy]

private lemma tensor_mul_ne_zero_of_finiteType [IsAlgClosed k] {L A : Type*}
    [CommRing L] [IsDomain L] [Algebra k L] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {x y : L ⊗[k] A} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis k L
  let c := TensorProduct.equivFinsuppOfBasisLeft (N := A) b
  have pick (t : L ⊗[k] A) (ht : t ≠ 0) : ∃ i, c t i ≠ 0 := by
    by_contra! h
    apply ht
    apply c.injective
    ext i
    simpa using h i
  obtain ⟨i, hi⟩ := pick x hx
  obtain ⟨j, hj⟩ := pick y hy
  -- Use a single point for both tensors by avoiding the zero locus of the product.
  obtain ⟨f, hf⟩ := exists_specialization (k := k) (mul_ne_zero hi hj)
  let F := productMap (AlgHom.id k L) ((Algebra.ofId k L).comp f)
  have key (t : L ⊗[k] A) (s) : F t = 0 → f (c t s) = 0 := by
    intro ht
    rw [show f (c t s) = b.repr (F t) s from (coord_specialize b f t s).symm, ht]
    simp
  intro hxy
  apply hf
  rw [map_mul]
  have hF : F x * F y = 0 := by rw [← map_mul, hxy, map_zero]
  exact (mul_eq_zero.mp hF).elim (fun h ↦ mul_eq_zero_of_left (key x i h) _)
    (fun h ↦ mul_eq_zero_of_right _ (key y j h))

private lemma mem_baseChange_mono {L A : Type*} [CommRing L] [Algebra k L] [CommRing A]
    [Algebra k A] {B C : Subalgebra k A} (h : B ≤ C) : B.baseChange L ≤ C.baseChange L := by
  rintro _ ⟨t, rfl⟩
  refine ⟨Algebra.TensorProduct.map (AlgHom.id L L) (Subalgebra.inclusion h) t, ?_⟩
  change (Algebra.TensorProduct.map (AlgHom.id L L) C.val).comp
    (Algebra.TensorProduct.map (AlgHom.id L L) (Subalgebra.inclusion h)) t = _
  rw [← Algebra.TensorProduct.map_id_comp]
  rfl

/-- Over an algebraically closed field the tensor product of two domains is a domain. -/
theorem isDomain_tensorProduct (k L M : Type*) [Field k] [IsAlgClosed k]
    [CommRing L] [IsDomain L] [CommRing M] [IsDomain M] [Algebra k L] [Algebra k M] :
    IsDomain (L ⊗[k] M) := by
  classical
  have : Nontrivial (L ⊗[k] M) :=
    nontrivial_of_algebraMap_injective_of_flat_left k L M (algebraMap k M).injective
  have : NoZeroDivisors (L ⊗[k] M) := ⟨by
    intro x y hxy
    by_contra! h
    obtain ⟨B, hB, hx⟩ := exists_fg_and_mem_baseChange x
    obtain ⟨C, hC, hy⟩ := exists_fg_and_mem_baseChange y
    let D := B ⊔ C
    have : Algebra.FiniteType k D := D.fg_iff_finiteType.mp (hB.sup hC)
    obtain ⟨x', rfl⟩ := mem_baseChange_mono (L := L) (B := B) (C := D) le_sup_left hx
    obtain ⟨y', rfl⟩ := mem_baseChange_mono (L := L) (B := C) (C := D) le_sup_right hy
    let F := Algebra.TensorProduct.map (AlgHom.id L L) D.val
    have hF : Function.Injective F :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    have hx' : x' ≠ 0 := fun e ↦ h.1 (by rw [e, map_zero])
    have hy' : y' ≠ 0 := fun e ↦ h.2 (by rw [e, map_zero])
    exact tensor_mul_ne_zero_of_finiteType hx' hy' (hF (by rwa [map_mul, map_zero]))⟩
  exact NoZeroDivisors.to_isDomain _

end TensorDomain

section GenericPair

/-- An algebraic dependence over `k(z)` transports into any coefficient algebra containing `i z`.
We first clear the rational-function denominators, so that the target need not be a field. -/
private lemma isAlgebraic_image {K T : Type*} [Field K] [Algebra k K] [CommRing T] [Nontrivial T]
    [Algebra k T] (i : K →ₐ[k] T) (z : K) [Algebra.IsAlgebraic k⟮z⟯ K]
    (A : Subalgebra k T) (hz : i z ∈ A) (x : K) : IsAlgebraic A (i x) := by
  have hi : Algebra.adjoin k {z} ≤ A.comap i := Algebra.adjoin_le (by simpa using hz)
  let g := (i.comp (Algebra.adjoin k {z}).val).codRestrict A fun t ↦ hi t.2
  have hg : Function.Injective g := fun _ _ h ↦ Subtype.ext (i.injective (congrArg Subtype.val h))
  have hx := (IntermediateField.isAlgebraic_adjoin_iff (F := k) (s := {z}) (x := x)).mp
    (Algebra.IsAlgebraic.isAlgebraic x)
  exact hx.ringHom_of_comp_eq g i hg rfl

private lemma injective_of_independent_of_isAlgebraic {T S ι : Type*} [CommRing T] [IsDomain T]
    [Algebra k T] [CommRing S] [Algebra k S] (f : T →ₐ[k] S) (v : ι → T)
    (hv : AlgebraicIndependent k (f ∘ v)) [Algebra.IsAlgebraic (Algebra.adjoin k (Set.range v)) T] :
    Function.Injective f := by
  let A := Algebra.adjoin k (Set.range v)
  let : Algebra T S := f.toAlgebra
  let : Algebra A S := (f.comp A.val).toAlgebra
  have := IsScalarTower.of_algebraMap_eq' (R := A) (S := T) (A := S) rfl
  apply Algebra.IsAlgebraic.injective_tower_top (R := A) (A := S) T
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  simp only [A, Algebra.adjoin_range_eq_range_aeval] at ha hb
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  change f (MvPolynomial.aeval v p) = f (MvPolynomial.aeval v q) at hab
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply] at hab
  exact Subtype.ext (congrArg (MvPolynomial.aeval v) (hv hab))

variable {K₁ K₂ E : Type*} [Field K₁] [Algebra k K₁] [Field K₂] [Algebra k K₂]
    [Field E] [Algebra k E] (e₁ : K₁ →ₐ[k] E) (e₂ : K₂ →ₐ[k] E)

/-- Faithfulness of the tensor map for abstractly given embeddings is linear disjointness of
 their actual images in the ambient field. -/
theorem linearDisjoint_iff_productMap_injective :
    e₁.fieldRange.LinearDisjoint e₂.fieldRange ↔ Function.Injective (productMap e₁ e₂) := by
  let q := Algebra.TensorProduct.congr (AlgEquiv.ofInjective e₁ e₁.injective)
    (AlgEquiv.ofInjective e₂ e₂.injective)
  have h : productMap e₁ e₂ = (e₁.range.mulMap e₂.range).comp q.toAlgHom := by
    ext <;> simp [q]
  rw [IntermediateField.linearDisjoint_iff', AlgHom.fieldRange_toSubalgebra,
    AlgHom.fieldRange_toSubalgebra, Subalgebra.linearDisjoint_iff_injective, h]
  simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, EquivLike.injective_comp]

variable (z₁ : K₁) (z₂ : K₂) [Algebra.IsAlgebraic k⟮z₁⟯ K₁] [Algebra.IsAlgebraic k⟮z₂⟯ K₂]

/-- If the tensor product is a domain, algebraic independence of the parameter images suffices
for the entire tensor product to embed. -/
theorem productMap_injective_of_isDomain [IsDomain (K₁ ⊗[k] K₂)]
    (h : AlgebraicIndependent k ![e₁ z₁, e₂ z₂]) : Function.Injective (productMap e₁ e₂) := by
  let i : K₁ →ₐ[k] K₁ ⊗[k] K₂ := includeLeft
  let j : K₂ →ₐ[k] K₁ ⊗[k] K₂ := includeRight
  let v : Fin 2 → K₁ ⊗[k] K₂ := ![i z₁, j z₂]
  let A := Algebra.adjoin k (Set.range v)
  have : Algebra.IsAlgebraic A (K₁ ⊗[k] K₂) := ⟨fun t ↦ t.induction_on isAlgebraic_zero
    (fun x y ↦ by
      have hx := isAlgebraic_image i z₁ A (Algebra.subset_adjoin ⟨0, rfl⟩) x
      have hy := isAlgebraic_image j z₂ A (Algebra.subset_adjoin ⟨1, rfl⟩) y
      simpa [i, j, includeLeft_apply, includeRight_apply, tmul_mul_tmul] using hx.mul hy)
    (fun _ _ ↦ IsAlgebraic.add)⟩
  apply injective_of_independent_of_isAlgebraic _ v
  convert h using 1
  funext t
  fin_cases t <;> simp [v, i, j]

/-- Over algebraically closed constants, independently placed one-variable function fields have
linearly disjoint images. -/
theorem linearDisjoint_of_independent [IsAlgClosed k] (h : AlgebraicIndependent k ![e₁ z₁, e₂ z₂]) :
    e₁.fieldRange.LinearDisjoint e₂.fieldRange := by
  have := isDomain_tensorProduct k K₁ K₂
  exact (linearDisjoint_iff_productMap_injective e₁ e₂).2
    (productMap_injective_of_isDomain e₁ e₂ z₁ z₂ h)

end GenericPair

section Lift

variable {K₁ K₂ E Ω : Type*} [Field K₁] [Algebra k K₁] [Field K₂] [Algebra k K₂]
    [Field E] [Algebra k E] [Field Ω] [Algebra k Ω]

/-- The image of the fraction field of a faithfully embedded tensor product is exactly the
field-theoretic compositum (not merely the subalgebra generated by the two fields). -/
theorem liftAlgHom_fieldRange_productMap (e₁ : K₁ →ₐ[k] E) (e₂ : K₂ →ₐ[k] E)
    [IsDomain (K₁ ⊗[k] K₂)] (he : Function.Injective (productMap e₁ e₂)) :
    (IsFractionRing.liftAlgHom he : FractionRing (K₁ ⊗[k] K₂) →ₐ[k] E).fieldRange =
      e₁.fieldRange ⊔ e₂.fieldRange := by
  rw [IsFractionRing.liftAlgHom_fieldRange, productMap_range]
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    change e₁.fieldRange.toSubalgebra ⊔ e₂.fieldRange.toSubalgebra ≤
      (e₁.fieldRange ⊔ e₂.fieldRange).toSubalgebra
    exact sup_le (IntermediateField.toSubalgebra_le_toSubalgebra.mpr le_sup_left)
      (IntermediateField.toSubalgebra_le_toSubalgebra.mpr le_sup_right)
  · apply sup_le
    · exact fun x hx ↦ IntermediateField.subset_adjoin _ _ (Algebra.mem_sup_left (x := x) hx)
    · exact fun x hx ↦ IntermediateField.subset_adjoin _ _ (Algebra.mem_sup_right (x := x) hx)

/-- Lift a pair given faithful maps out of the tensor product. In this form there are no
assumptions at all on the transcendence degrees or on algebraic closure of the base field. -/
theorem exists_lift_of_injective [IsAlgClosed Ω] (e₁ : K₁ →ₐ[k] E) (e₂ : K₂ →ₐ[k] E)
    (b₁ : K₁ →ₐ[k] Ω) (b₂ : K₂ →ₐ[k] Ω) (he : Function.Injective (productMap e₁ e₂))
    (hb : Function.Injective (productMap b₁ b₂))
    [Algebra.IsAlgebraic ↥(e₁.fieldRange ⊔ e₂.fieldRange) E] :
    ∃ σ : E →ₐ[k] Ω, σ.comp e₁ = b₁ ∧ σ.comp e₂ = b₂ := by
  have := he.isDomain (productMap e₁ e₂).toRingHom
  let F := FractionRing (K₁ ⊗[k] K₂)
  let i : F →ₐ[k] E := IsFractionRing.liftAlgHom he
  let j : F →ₐ[k] Ω := IsFractionRing.liftAlgHom hb
  have : Algebra.IsAlgebraic i.fieldRange E := by
    rw [show i.fieldRange = _ from liftAlgHom_fieldRange_productMap e₁ e₂ he]
    infer_instance
  let q : F ≃ₐ[k] i.fieldRange := AlgEquiv.ofInjectiveField i
  obtain ⟨σ, hσ⟩ :=
    IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E) (j.comp q.symm.toAlgHom)
  have h (x : F) : σ (i x) = j x := by
    calc σ (i x) = (j.comp q.symm.toAlgHom) (q x) := DFunLike.congr_fun hσ (q x)
         _ = j x := by simp
  have h' (t : K₁ ⊗[k] K₂) : σ (productMap e₁ e₂ t) = productMap b₁ b₂ t := by
    simpa [i, j] using h (algebraMap _ F t)
  refine ⟨σ, AlgHom.ext fun x ↦ ?_, AlgHom.ext fun y ↦ ?_⟩
  · simpa using h' (x ⊗ₜ[k] 1)
  · simpa using h' (1 ⊗ₜ[k] y)

/-- **Simultaneous extension of a generic pair.** Each `Kᵢ` is algebraic over its own
one-parameter field. If both pairs of parameter images are algebraically independent and `E` is
algebraic over the source compositum, some `k`-embedding `E → Ω` realizes both prescribed maps. -/
theorem exists_lift_of_independent [IsAlgClosed k] [IsAlgClosed Ω]
    (e₁ : K₁ →ₐ[k] E) (e₂ : K₂ →ₐ[k] E) (b₁ : K₁ →ₐ[k] Ω) (b₂ : K₂ →ₐ[k] Ω)
    (z₁ : K₁) (z₂ : K₂) [Algebra.IsAlgebraic k⟮z₁⟯ K₁] [Algebra.IsAlgebraic k⟮z₂⟯ K₂]
    (he : AlgebraicIndependent k ![e₁ z₁, e₂ z₂]) (hb : AlgebraicIndependent k ![b₁ z₁, b₂ z₂])
    [Algebra.IsAlgebraic ↥(e₁.fieldRange ⊔ e₂.fieldRange) E] :
    ∃ σ : E →ₐ[k] Ω, σ.comp e₁ = b₁ ∧ σ.comp e₂ = b₂ := by
  have := isDomain_tensorProduct k K₁ K₂
  exact exists_lift_of_injective e₁ e₂ b₁ b₂ (productMap_injective_of_isDomain e₁ e₂ z₁ z₂ he)
    (productMap_injective_of_isDomain b₁ b₂ z₁ z₂ hb)

end Lift
end Erdos104.IndependentLift

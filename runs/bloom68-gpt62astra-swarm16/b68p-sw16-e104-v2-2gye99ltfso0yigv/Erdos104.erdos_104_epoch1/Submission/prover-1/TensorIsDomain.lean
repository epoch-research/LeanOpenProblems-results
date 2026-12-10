import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-! # Tensor products over algebraically closed fields

Only the domain argument from `TensorGeneric` (f223) is needed: detect a nonzero
tensor by a basis coefficient, specialize a finite-type algebra at a closed point,
and reduce the general case to a common finitely generated subalgebra.
-/

namespace Erdos104.ProductExtraction

open scoped TensorProduct

universe u v w

variable {k : Type u} [Field k]

/-- A nonzero function on a reduced finite-type `k`-algebra stays nonzero at a point
valued in any algebraically closed extension `Ω` of `k`. -/
private theorem exists_algHom_ne_zero_of_finiteType (Ω : Type*) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {B : Type*} [CommRing B] [IsReduced B] [Algebra k B] [Algebra.FiniteType k B]
    {b : B} (hb : b ≠ 0) : ∃ f : B →ₐ[k] Ω, f b ≠ 0 := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  have hm : ∃ M : Ideal B, M.IsMaximal ∧ b ∉ M := by
    by_contra! hall
    have h : b ∈ (⊥ : Ideal B).jacobson := Ideal.mem_sInf.mpr fun M hM ↦ hall M hM.2
    rw [← Ideal.radical_eq_jacobson, Ideal.radical_bot_of_isReduced, Ideal.mem_bot] at h
    exact hb h
  obtain ⟨M, hM, hbM⟩ := hm
  let : Field (B ⧸ M) := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ M)
  let f : (B ⧸ M) →ₐ[k] Ω := IsAlgClosed.lift
  exact ⟨f.comp (Ideal.Quotient.mkₐ k M), fun h ↦ hbM <| Ideal.Quotient.eq_zero_iff_mem.mp <|
    f.injective (h.trans f.map_zero.symm)⟩

section Domain

variable {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- A nonzero tensor has a nonzero coefficient in `B`. A specialization of `B` keeping
this coefficient nonzero keeps the entire tensor nonzero. -/
private theorem exists_detecting_coefficient (C : Type*) [CommRing C] [Algebra k C]
    {x : A ⊗[k] B} (hx : x ≠ 0) :
    ∃ b : B, b ≠ 0 ∧ ∀ f : B →ₐ[k] C, f b ≠ 0 →
      Algebra.TensorProduct.map (AlgHom.id k A) f x ≠ 0 := by
  classical
  let e := Module.Free.chooseBasis k A
  let coord := TensorProduct.equivFinsuppOfBasisLeft (N := B) e
  have hi : ∃ i, coord x i ≠ 0 := by
    by_contra! h
    exact hx (coord.injective (by ext i; simp [h i]))
  obtain ⟨i, hi⟩ := hi
  refine ⟨coord x i, hi, fun f h hf ↦ h ?_⟩
  let m := Algebra.TensorProduct.map (AlgHom.id k A) f
  have compat (z : A ⊗[k] B) : f (coord z i) = TensorProduct.equivFinsuppOfBasisLeft e (m z) i := by
    induction z with
    | zero => simp
    | add s t hs ht => simp [hs, ht]
    | tmul a b => simp [coord, m]
  simp only [compat, show m x = 0 from hf, map_zero, Finsupp.zero_apply]

variable [IsDomain A] [IsDomain B] [IsAlgClosed k]

private theorem isDomain_tensor_of_finiteType [Algebra.FiniteType k B] : IsDomain (A ⊗[k] B) := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  refine ⟨⟨fun {x y} h ↦ ?_⟩, inferInstance⟩
  by_contra! hxy
  obtain ⟨b, hb, hbx⟩ := exists_detecting_coefficient k hxy.1
  obtain ⟨c, hc, hcy⟩ := exists_detecting_coefficient k hxy.2
  obtain ⟨f, hf⟩ := exists_algHom_ne_zero_of_finiteType (k := k) k (mul_ne_zero hb hc)
  rw [map_mul, mul_ne_zero_iff] at hf
  have : IsDomain (A ⊗[k] k) := (Algebra.TensorProduct.rid k A A).toMulEquiv.isDomain_iff.mpr inferInstance
  exact (mul_ne_zero (hbx f hf.1) (hcy f hf.2)) <| by rw [← map_mul, h, map_zero]

omit [IsDomain A] [IsDomain B] [IsAlgClosed k] in
private theorem subalgebra_baseChange_mono {C D : Subalgebra k B} (h : C ≤ D) :
    C.baseChange A ≤ D.baseChange A := by
  rintro x ⟨z, rfl⟩
  refine ⟨Algebra.TensorProduct.map (AlgHom.id A A) (Subalgebra.inclusion h) z, ?_⟩
  change (Algebra.TensorProduct.map (AlgHom.id A A) D.val).comp
    (Algebra.TensorProduct.map (AlgHom.id A A) (Subalgebra.inclusion h)) z = _
  rw [← Algebra.TensorProduct.map_comp, Subalgebra.val_comp_inclusion]
  rfl

/-- Over an algebraically closed field the tensor of domains is a domain. No finiteness
of either factor is needed: two putative zero divisors live over a common finite-type
subalgebra, and over a field that subalgebra stays embedded after tensoring. -/
private theorem isDomain_tensor_of_isAlgClosed : IsDomain (A ⊗[k] B) := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  refine ⟨⟨fun {x y} h ↦ ?_⟩, inferInstance⟩
  obtain ⟨S, hS, hx⟩ := exists_fg_and_mem_baseChange x
  obtain ⟨T, hT, hy⟩ := exists_fg_and_mem_baseChange y
  let D := S ⊔ T
  have : Algebra.FiniteType k D := D.fg_iff_finiteType.mp (hS.sup hT)
  have : IsDomain (A ⊗[k] D) := isDomain_tensor_of_finiteType
  let f := Algebra.TensorProduct.map (AlgHom.id A A) D.val
  have hf : Function.Injective f := Module.Flat.lTensor_preserves_injective_linearMap
    D.val.toLinearMap Subtype.val_injective
  obtain ⟨x', hx' : f x' = x⟩ := subalgebra_baseChange_mono (D := D) le_sup_left hx
  obtain ⟨y', hy' : f y' = y⟩ := subalgebra_baseChange_mono (D := D) le_sup_right hy
  have h' : x' * y' = 0 := hf (by rw [map_mul, hx', hy', h, map_zero])
  rcases mul_eq_zero.mp h' with hx0 | hy0
  · exact Or.inl (hx' ▸ hx0 ▸ f.map_zero)
  · exact Or.inr (hy' ▸ hy0 ▸ f.map_zero)

end Domain

/-- An arbitrary pair of field extensions of an algebraically closed field has a domain
as its tensor product. In particular, the extensions need not be finitely generated. -/
theorem tensor_isDomain (k : Type u) (E : Type v) (L : Type w)
    [Field k] [Field E] [Field L] [IsAlgClosed k] [Algebra k E] [Algebra k L] :
    IsDomain (E ⊗[k] L) := isDomain_tensor_of_isAlgClosed

end Erdos104.ProductExtraction

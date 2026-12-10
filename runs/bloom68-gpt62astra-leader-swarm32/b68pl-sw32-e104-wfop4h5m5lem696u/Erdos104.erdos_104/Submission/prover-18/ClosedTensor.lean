import Mathlib

/-! K-points separating nonzero functions on a finite-type domain; domain
property of tensor products over an algebraically closed field. -/
namespace Erdos104.ClosedTensor
open TensorProduct
noncomputable section

variable {k : Type*} [Field k] [IsAlgClosed k]

theorem separate_one (D : Type*) [CommRing D] [IsDomain D] [Algebra k D] [Algebra.FiniteType k D]
    {d : D} (hd : d ≠ 0) : ∃ f : D →ₐ[k] k, f d ≠ 0 := by
  classical
  have := isJacobsonRing_of_finiteType (A:=k) (B:=D)
  have ht : (⊥ : Ideal D).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  obtain ⟨I,hI,hx⟩ : ∃I : Ideal D, I.IsMaximal ∧ d ∉ I := by
    by_contra! h
    exact hd <| Ideal.mem_bot.mp <| ht ▸
      (show d ∈ (⊥ : Ideal D).jacobson from Ideal.mem_sInf.mpr fun _ hj => h _ hj.2)
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing k (D ⧸ I)
  let e := AlgEquiv.ofBijective (Algebra.ofId k (D ⧸ I)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k I),fun h => hx ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply e.symm.injective
  rwa [map_zero]

theorem specialize (D : Type*) [CommRing D] [IsDomain D] [Algebra k D] [Algebra.FiniteType k D]
    (s : Finset D) (hs : ∀x ∈ s,x ≠ 0) : ∃ f : D →ₐ[k] k, ∀x ∈ s,f x ≠ 0 := by
  obtain ⟨f,hf⟩ := separate_one (k:=k) D (Finset.prod_ne_zero_iff.mpr hs)
  exact ⟨f,Finset.prod_ne_zero_iff.mp <| by rwa [map_prod] at hf⟩

section Tensor
variable {A D : Type*} [CommRing A] [IsDomain A] [Algebra k A]
    [CommRing D] [IsDomain D] [Algebra k D]

/-- When the coefficient algebra is finite type, choose two nonzero
coordinates using a common vector-space basis of `A`, and then specialize
those two coordinate coefficients simultaneously. -/
theorem finiteType_domain [Algebra.FiniteType k D] : IsDomain (A ⊗[k] D) := by
  classical
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨?_,inferInstance⟩
  constructor
  intro x y hxy
  by_contra! hn
  let b := Module.Free.chooseBasis k A
  let e := TensorProduct.equivFinsuppOfBasisLeft (N:=D) b
  have coeff {x:A ⊗[k] D} (hx:x≠0) : ∃i,e x i ≠ 0 := by
    by_contra! h
    exact hx <| e.injective <| by ext i; simp [h i]
  obtain ⟨i,hi⟩ := coeff hn.1
  obtain ⟨j,hj⟩ := coeff hn.2
  obtain ⟨f,hf⟩ := separate_one (k:=k) D (mul_ne_zero hi hj)
  let P := (Algebra.TensorProduct.rid k k A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) f)
  have eval (t:A ⊗[k] D) l : b.repr (P t) l = f (e t l) := by
    induction t with
    | zero => simp
    | tmul a d => simp [P,e,smul_eq_mul,mul_comm]
    | add t s h g => simp [h,g]
  have h := congrArg P hxy
  rw [map_mul,map_zero] at h
  rw [map_mul] at hf
  rcases mul_eq_zero.mp h with h|h
  · exact (mul_ne_zero_iff.mp hf).1 <| by rw [←eval x i,h]; simp
  · exact (mul_ne_zero_iff.mp hf).2 <| by rw [←eval y j,h]; simp

omit [IsAlgClosed k] [IsDomain A] [IsDomain D] in
private theorem enlarge {S T : Subalgebra k D} (h : S≤T) {x : A ⊗[k] D}
    (hx : x ∈ S.baseChange A) : x ∈ T.baseChange A := by
  obtain ⟨z,rfl⟩ := hx
  refine ⟨Algebra.TensorProduct.map (AlgHom.id A A) (Subalgebra.inclusion h) z,?_⟩
  change (Algebra.TensorProduct.map (.id A A) T.val).comp
    (Algebra.TensorProduct.map (.id A A) (Subalgebra.inclusion h)) z = _
  rw [← Algebra.TensorProduct.map_id_comp]; rfl

/-- The tensor product of **arbitrary** commutative domains over an
algebraically closed field is a domain. No finite generation or
characteristic-zero assumption. -/
theorem domain : IsDomain (A ⊗[k] D) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨?_,inferInstance⟩
  constructor
  intro x y hxy
  obtain ⟨S,hS,hx⟩ := exists_fg_and_mem_baseChange x
  obtain ⟨T,hT,hy⟩ := exists_fg_and_mem_baseChange y
  let U := S ⊔ T
  have hU : U.FG := hS.sup hT
  have := U.fg_iff_finiteType.mp hU
  have := finiteType_domain (k:=k) (A:=A) (D:=U)
  let f := Algebra.TensorProduct.map (AlgHom.id A A) U.val
  have inj : Function.Injective f := Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  obtain ⟨z,hz⟩ := enlarge (show S≤U from le_sup_left) hx
  obtain ⟨w,hw⟩ := enlarge (show T≤U from le_sup_right) hy
  have hz' : f z = x := hz
  have hw' : f w = y := hw
  have h : z*w=0 := inj <| by rw [map_mul,hz',hw',hxy,map_zero]
  rcases mul_eq_zero.mp h with rfl|rfl
  · exact .inl (hz'.symm.trans (map_zero f))
  · exact .inr (hw'.symm.trans (map_zero f))
end Tensor

end
end Erdos104.ClosedTensor

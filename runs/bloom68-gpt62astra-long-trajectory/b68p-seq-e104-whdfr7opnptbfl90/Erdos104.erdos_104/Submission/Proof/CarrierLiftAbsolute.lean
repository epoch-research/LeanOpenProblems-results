import Submission.Proof.CarrierLiftComponents
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! # Extending the constants of a marked component

A factorization after a constant extension uses finitely many coefficients.
Specialize their algebra, **including their inverses**, back to the closed
constant field. Both factor supports are preserved. -/
namespace Audit104.CarrierLift
noncomputable section
open MvPolynomial
variable {k A : Type*} [Field k] [Field A] [Algebra k A]

private theorem specialize [IsAlgClosed k] {R : Type*} [CommRing R] [Nontrivial R] [Algebra k R]
    [Algebra.FiniteType k R] : Nonempty (R →ₐ[k] k) := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field I
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType k (R ⧸ I))
  have : Algebra.IsAlgebraic k (R ⧸ I) := by
    rw [Algebra.isAlgebraic_iff_isIntegral,← algebraMap_isIntegral_iff]
    rw [← show f.toRingHom.comp MvPolynomial.C = algebraMap k (R ⧸ I) from RingHom.ext f.commutes]
    exact MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing f.toRingHom hf
  let j : (R ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  exact ⟨j.comp (Ideal.Quotient.mkₐ k I)⟩

omit [Algebra k A] in
private theorem unit_of_support {σ : Type*} {p : MvPolynomial σ A} {q : MvPolynomial σ k}
    (ne : p ≠ 0) (h : p.support = q.support) (hu : IsUnit q) : IsUnit p := by
  have eq : p.totalDegree = q.totalDegree := by unfold totalDegree; rw [h]
  have he := totalDegree_eq_zero_iff_eq_C.mp (eq.trans (isUnit_iff_totalDegree_of_isReduced.mp hu).2)
  have hn : p.coeff 0 ≠ 0 := fun e ↦ ne (he.trans (e ▸ C_0))
  exact he ▸ (isUnit_iff_ne_zero.mpr hn).map C

/-- Over algebraically closed constants, irreducible remains irreducible after
**arbitrary** field extension. No assumption about finite generation of `A`. -/
theorem absolute_irreducible [IsAlgClosed k] {σ : Type*} {F : MvPolynomial σ k} (irr : Irreducible F) :
    Irreducible (F.map (algebraMap k A)) := by
  classical
  let i := algebraMap k A
  have inj := MvPolynomial.map_injective (σ := σ) i i.injective
  have nz : F.map i ≠ 0 := fun e ↦ irr.ne_zero (inj (e.trans (map_zero _).symm))
  constructor
  · exact fun h ↦ irr.not_isUnit (unit_of_support irr.ne_zero (support_map_of_injective F i.injective).symm h)
  · intro p q he
    let S := p.coeffs ∪ q.coeffs
    let T := S ∪ S.image (·⁻¹)
    let B := Algebra.adjoin k (T : Set A)
    have : Algebra.FiniteType k B := Algebra.FiniteType.adjoin_of_finite T.finite_toSet
    obtain ⟨f⟩ := specialize (k := k) (R := B)
    have inB {a : A} (h : a ∈ S) : a ∈ B := Algebra.subset_adjoin (Finset.mem_union_left _ h : a ∈ T)
    have unit {a : B} (h : (a:A) ∈ S) (hn : (a:A) ≠ 0) : IsUnit a := by
      have inv : (a:A)⁻¹ ∈ B := Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h) : (a:A)⁻¹ ∈ T)
      apply isUnit_iff_exists_inv.mpr; exact ⟨⟨_,inv⟩,Subtype.ext (mul_inv_cancel₀ hn)⟩
    have lift (g : MvPolynomial σ A) (sub : g.coeffs ⊆ S) : ∃ u : MvPolynomial σ B,
        u.map B.val.toRingHom = g ∧ (u.map f.toRingHom).support = g.support := by
      obtain ⟨u,eu⟩ := mem_range_map_iff_coeffs_subset.mpr (fun a ha ↦ ⟨⟨a,inB (sub ha)⟩,rfl⟩ :
        (g.coeffs : Set A) ⊆ Set.range B.val.toRingHom)
      refine ⟨u,eu,Finset.ext fun e ↦ ?_⟩
      have ce : B.val (u.coeff e) = g.coeff e := by simp only [← eu,coeff_map]; rfl
      simp only [mem_support_iff,coeff_map]
      constructor
      · intro hf hz; exact hf (by rw [show u.coeff e = 0 from Subtype.ext (ce.trans hz),map_zero])
      · intro hn; exact ((unit (show B.val (u.coeff e) ∈ S from ce.symm ▸ sub (coeff_mem_coeffs _ hn)) (ce.trans_ne hn)).map f).ne_zero
    obtain ⟨p',ep,hp⟩ := lift p Finset.subset_union_left
    obtain ⟨q',eq,hq⟩ := lift q Finset.subset_union_right
    have H : F.map (algebraMap k B) = p'*q' := by
      apply MvPolynomial.map_injective B.val.toRingHom (show Function.Injective B.val.toRingHom from Subtype.val_injective)
      rw [map_mul,ep,eq,map_map]; exact he
    have H' := congrArg (MvPolynomial.map f.toRingHom) H
    rw [map_mul,map_map,show f.toRingHom.comp (algebraMap k B) = RingHom.id k from RingHom.ext f.commutes,map_id] at H'
    rcases irr.isUnit_or_isUnit H' with h|h
    · exact Or.inl (unit_of_support (left_ne_zero_of_mul (he ▸ nz)) hp.symm h)
    · exact Or.inr (unit_of_support (right_ne_zero_of_mul (he ▸ nz)) hq.symm h)

/-- Reinterpret the two indeterminates in the order `k[X][Y]`. -/
theorem vertical_universal (F : Bivar k) : vertical F (Polynomial.X : Polynomial A) =
    (Polynomial.Bivariate.equivMvPolynomial A).symm (F.map (algebraMap k A)) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [vertical,val₂,Polynomial.algebraMap_eq,IsScalarTower.algebraMap_apply k A (Polynomial (Polynomial A))]
  | add p q hp hq => simp_all [vertical,val₂]
  | mul_X p j hp => fin_cases j <;> simp_all [vertical,val₂]

/-- In particular there is no geometric irreducibility premise on the enlarged
first pure closure in the residual theorem. -/
theorem Model.extend [IsAlgClosed k] {F : Bivar k} (h : Model F) : Irreducible (vertical F (Polynomial.X : Polynomial A)) := by
  have ir := h.irreducible; rw [vertical_universal, MulEquiv.irreducible_iff] at ir
  have orig : Irreducible F := by simpa only [Algebra.algebraMap_self,MvPolynomial.map_id] using ir
  rw [vertical_universal,MulEquiv.irreducible_iff]; exact absolute_irreducible orig
end
end Audit104.CarrierLift

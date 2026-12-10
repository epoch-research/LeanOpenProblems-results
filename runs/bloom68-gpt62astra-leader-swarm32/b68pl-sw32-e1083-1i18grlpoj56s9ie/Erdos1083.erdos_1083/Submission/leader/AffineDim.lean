import Submission.HypersurfacePurity

/-!
# Dimension and purity of finite-type affine coordinate domains

These are natural-number-valued dimensions.  Over a finite-type algebra, each
prime quotient has finite transcendence degree.  Mathlib's (possibly nonlinear)
Noether normalization suffices here, since only dimension, not degree, is involved.
-/

namespace Erdos1083.Affine
open Algebra MvPolynomial Function

variable (k : Type*) {S : Type*} [Field k] [CommRing S] [Algebra k S]

/-- The intrinsic dimension of the affine locus defined by a prime, expressed in terms
of the actual coordinate ring, without choices of normalization or function-field lifts. -/
noncomputable def dim (I : Ideal S) : ℕ := (trdeg k (S ⧸ I)).toNat

/-- A transcendence basis reads off the intrinsic dimension. -/
theorem dim_of_basis (I : Ideal S) [I.IsPrime] {τ : Type*} [Fintype τ] {x : τ → S ⧸ I}
    (hx : IsTranscendenceBasis k x) : dim k I = Fintype.card τ := by
  have h := congrArg Cardinal.toNat hx.lift_cardinalMk_eq_trdeg
  exact (by simpa [dim] using h.symm)

theorem dim_antitone [Algebra.FiniteType k S] {I J : Ideal S} (hIJ : I ≤ J) : dim k J ≤ dim k I :=
  Cardinal.toNat_le_toNat (trdeg_le_of_surjective (Ideal.Quotient.factorₐ k hIJ)
    (Ideal.Quotient.factor_surjective hIJ)) (trdeg_lt_aleph0_of_finiteType (R := k) (S := S ⧸ I))

variable [Algebra.FiniteType k S]

/-- For a proper principal cut on an irreducible finite-type affine variety,
*every* minimal component has dimension exactly one less. -/
theorem dim_section_add_one (I Q : Ideal S) [I.IsPrime] {f : S} (hf : f ∉ I)
    (hm : Q ∈ (I ⊔ Ideal.span {f}).minimalPrimes) : dim k Q + 1 = dim k I := by
  classical
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  obtain ⟨r,φ,hφ,hi⟩ := exists_integral_inj_algHom_of_fg k (S ⧸ I)
  let R := MvPolynomial (Fin r) k
  let : Algebra R (S ⧸ I) := φ.toRingHom.toAlgebra
  have hT : IsScalarTower k R (S ⧸ I) := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have hfd : FaithfulSMul R (S ⧸ I) := (faithfulSMul_iff_algebraMap_injective _ _).2 hφ
  have hint : Algebra.IsIntegral R (S ⧸ I) := algebraMap_isIntegral_iff.mp hi
  have hb := (IsTranscendenceBasis.mvPolynomial (Fin r) k).algebraMap_comp (A := S ⧸ I)
  have hparent : dim k I = r := by simpa using dim_of_basis k I hb
  obtain ⟨i,x,hx⟩ := Purity.exists_basis_on_component (σ := Fin r) (k := k) I Q hf hm
  have := hm.isPrime
  rw [dim_of_basis k Q hx, hparent]
  simpa using (Fintype.card_congr (Equiv.optionSubtypeNe i))

/-- Proper inclusion of prime ideals gives a strict dimension drop. -/
theorem dim_strictAnti {I J : Ideal S} [I.IsPrime] [J.IsPrime] (hIJ : I < J) : dim k J < dim k I := by
  obtain ⟨f,hfJ,hfI⟩ := SetLike.exists_of_lt hIJ
  obtain ⟨Q,hm,hQJ⟩ := Ideal.exists_minimalPrimes_le (I := I ⊔ Ideal.span {f})
    (sup_le hIJ.le (J.span_singleton_le_iff_mem.mpr hfJ))
  have h := dim_section_add_one k I Q hfI hm
  have h' := dim_antitone k hQJ
  omega

end Erdos1083.Affine

#print axioms Erdos1083.Affine.dim_section_add_one
#print axioms Erdos1083.Affine.dim_strictAnti

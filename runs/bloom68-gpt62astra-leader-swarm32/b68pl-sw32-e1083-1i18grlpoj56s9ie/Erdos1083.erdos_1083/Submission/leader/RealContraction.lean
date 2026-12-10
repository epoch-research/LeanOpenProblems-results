import FormalConjecturesUtil

/-!
# Real loci by contracting a complex coordinate ideal

No test for being defined over the reals is needed to apply a real affine curve estimate to
real sites on a complex irreducible curve. On contraction, dimension is unchanged and the whole
filtered Hilbert function costs at most the coefficient extension degree (two for `ℂ/ℝ`).
-/
namespace Erdos1083.RealContraction
noncomputable section
open MvPolynomial Module

variable {σ k K : Type} [Field k] [Field K] [Algebra k K]

/-- Contraction under a coefficient inclusion, fixing all spatial variables. -/
abbrev contract (k : Type) [Field k] [Algebra k K] (I : Ideal (MvPolynomial σ K)) :
    Ideal (MvPolynomial σ k) := I.comap (MvPolynomial.map (algebraMap k K))

instance (I : Ideal (MvPolynomial σ K)) [I.IsPrime] : (contract k I).IsPrime :=
  Ideal.comap_isPrime _ I

/-- The embedding of the contracted coordinate ring into the original coordinate ring. -/
noncomputable def embedding (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial σ k ⧸ contract k I →ₐ[k] MvPolynomial σ K ⧸ I :=
  Ideal.quotientMapₐ I (mapAlgHom (Algebra.ofId k K)) le_rfl

theorem embedding_injective (I : Ideal (MvPolynomial σ K)) :
    Function.Injective (embedding (k := k) I) := Ideal.quotientMap_injective

/-- Natural Hilbert slice (definitionally the filtered slice of the affine degree APIs). -/
abbrev slice {k : Type} [Field k] (I : Ideal (MvPolynomial σ k)) (D : ℕ) :=
  (restrictTotalDegree σ k D).map (Ideal.Quotient.mkₐ k I).toLinearMap

/-- The complete filtered upper bound after finite scalar contraction. -/
theorem hilbert_contract_le [Finite σ] [FiniteDimensional k K] (I : Ideal (MvPolynomial σ K)) (D : ℕ) :
    finrank k (slice (contract k I) D) ≤ finrank k K * finrank K (slice I D) := by
  let A := slice (contract k I) D
  let B := slice I D
  have hi (v : A) : embedding I v.val ∈ B := by
    obtain ⟨p,hp,hq⟩ := v.property
    rw [← hq]
    refine ⟨map (algebraMap k K) p,?_,rfl⟩
    apply (mem_restrictTotalDegree ..).mpr
    rw [totalDegree, support_map_of_injective p (algebraMap k K).injective]
    exact (mem_restrictTotalDegree ..).mp hp
  let F : A →ₗ[k] B := ((embedding I).toLinearMap.comp A.subtype).codRestrict (B.restrictScalars k) hi
  have hinj : Function.Injective F := fun _ _ he ↦ Subtype.ext <| embedding_injective I (congrArg Subtype.val he)
  have : FiniteDimensional k B := Module.Finite.trans K B
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (finrank_mul_finrank k K B).symm

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- The prime's dimension is unchanged on algebraic coefficient contraction. -/
theorem trdeg_contract [Algebra.IsIntegral k K] (I : Ideal (MvPolynomial σ K)) [I.IsPrime] :
    Algebra.trdeg k (MvPolynomial σ k ⧸ contract k I) = Algebra.trdeg K (MvPolynomial σ K ⧸ I) := by
  let A := MvPolynomial σ k ⧸ contract k I
  let B := MvPolynomial σ K ⧸ I
  let : Algebra (MvPolynomial σ k) (MvPolynomial σ K) := MvPolynomial.algebraMvPolynomial
  let : Algebra A B := Ideal.quotientAlgebra (R := MvPolynomial σ k) (I := I)
  have : Algebra.IsIntegral (MvPolynomial σ k) (MvPolynomial σ K) :=
    ⟨fun f ↦ MvPolynomial.isIntegral_iff_isIntegral_coeff.mpr fun _ ↦ Algebra.IsIntegral.isIntegral _⟩
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.quotient (R := MvPolynomial σ k) (I := I)
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective ..).mpr Ideal.algebraMap_quotient_injective
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq (R := k) (S := A) (A := B) fun c ↦ ((embedding (k := k) I).commutes c).symm
  have : IsDomain A := Ideal.Quotient.isDomain _
  have : IsDomain B := Ideal.Quotient.isDomain _
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap k A).injective
  have : FaithfulSMul K B := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap K B).injective
  have h1 := trdeg_add_eq k A (A := B)
  have h2 := trdeg_add_eq k K (A := B)
  rw [trdeg_eq_zero (R := A) (A := B),add_zero] at h1
  rw [trdeg_eq_zero (R := k) (A := K),zero_add] at h2
  exact h1.trans h2.symm

/-- Every base-field site on `I` specializes the contracted ideal. -/
theorem contract_le_ker_of_le_ker (I : Ideal (MvPolynomial σ K)) (x : σ → k)
    (h : I ≤ RingHom.ker (aeval ((algebraMap k K) ∘ x))) :
    contract k I ≤ RingHom.ker (aeval x) := by
  intro p hp
  change aeval x p = 0
  apply (aeval_algebraMap_eq_zero_iff K x p).mp
  rw [← aeval_map_algebraMap K]
  exact h hp

/-- End-to-end real input for a complex affine curve bound. Its degree coefficient
is multiplied by at most two even when the defining prime is not real-defined. -/
theorem real_curve [Finite σ] (I : Ideal (MvPolynomial σ ℂ)) [I.IsPrime] {e : ℕ}
    (hd : (Algebra.trdeg ℂ (MvPolynomial σ ℂ ⧸ I)).toNat = 1)
    (hH : ∀ D, finrank ℂ (slice I D) ≤ e * (D + 1)) :
    (contract ℝ I).IsPrime ∧ (Algebra.trdeg ℝ (MvPolynomial σ ℝ ⧸ contract ℝ I)).toNat = 1 ∧
    (∀ D, finrank ℝ (slice (contract ℝ I) D) ≤ (2*e)*(D+1)) ∧
    ∀ x : σ → ℝ, I ≤ RingHom.ker (aeval ((algebraMap ℝ ℂ) ∘ x)) →
      contract ℝ I ≤ RingHom.ker (aeval x) := by
  refine ⟨inferInstance, by rwa [trdeg_contract], ?_, contract_le_ker_of_le_ker I⟩
  intro D
  calc
    _ ≤ _ := hilbert_contract_le (k := ℝ) I D
    _ ≤ finrank ℝ ℂ * (e*(D+1)) := Nat.mul_le_mul_left _ (hH D)
    _ = _ := by rw [Complex.finrank_real_complex, Nat.mul_assoc]

end
end Erdos1083.RealContraction
#print axioms Erdos1083.RealContraction.trdeg_contract
#print axioms Erdos1083.RealContraction.hilbert_contract_le
#print axioms Erdos1083.RealContraction.contract_le_ker_of_le_ker

#print axioms Erdos1083.RealContraction.real_curve

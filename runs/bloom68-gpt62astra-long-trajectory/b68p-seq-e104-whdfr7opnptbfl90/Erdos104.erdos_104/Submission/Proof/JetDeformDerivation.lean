import Submission.Proof.LocalDerivParameter
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-! # Extending a derivation with stationary transcendence parameters

The derivation on the coefficient field is not discarded when passing to
larger fields. A coefficientwise polynomial derivation extends across the
fraction field and the separable algebraic extension. -/
namespace Audit104.JetDeform
noncomputable section
open MvPolynomial IntermediateField
variable {k E L ι : Type*} [Field k] [Field E] [Field L] [Algebra k E]

private def coeffLinear (D : Derivation k E E) : MvPolynomial ι E →ₗ[k] MvPolynomial ι E :=
  ((AddMonoidAlgebra.coeffLinearEquiv E).symm.restrictScalars k).toLinearMap.comp
    ((Finsupp.mapRange.linearMap D.toLinearMap).comp
      ((AddMonoidAlgebra.coeffLinearEquiv E).restrictScalars k).toLinearMap)

private theorem coeffLinear_monomial (D : Derivation k E E) (m : ι →₀ ℕ) (a : E) :
    coeffLinear D (monomial m a) = monomial m (D a) := by
  classical
  ext n
  change D ((monomial m a : MvPolynomial ι E).coeff n) = _
  simp only [coeff_monomial, apply_ite D, map_zero]

/-- Differentiate the coefficients, not the variables. -/
def polynomialHorizontal (D : Derivation k E E) : Derivation k (MvPolynomial ι E) (MvPolynomial ι E) :=
  Derivation.mk' (coeffLinear D) fun p q ↦ by
    induction p using MvPolynomial.induction_on' with
    | add a b ha hb => simp only [add_mul,map_add,add_smul,smul_add,ha,hb]; abel
    | monomial m a =>
      induction q using MvPolynomial.induction_on' with
      | add a b ha hb => simp only [mul_add,map_add,smul_add,add_smul,ha,hb]; abel
      | monomial n b => simp only [smul_eq_mul,monomial_mul,coeffLinear_monomial,D.leibniz,
          smul_eq_mul,add_comm n m, map_add]

@[simp] theorem polynomialHorizontal_C (D : Derivation k E E) (a : E) :
    polynomialHorizontal (ι := ι) D (C a) = C (D a) := coeffLinear_monomial D 0 a

@[simp] theorem polynomialHorizontal_X (D : Derivation k E E) (i : ι) :
    polynomialHorizontal D (X i) = 0 := by
  change coeffLinear D (monomial _ 1) = _
  rw [coeffLinear_monomial,D.map_one_eq_zero,map_zero]

variable [Algebra E L] [Algebra k L] [IsScalarTower k E L]

/-- Extend an arbitrary base derivation, killing a given separating
transcendence basis. No finite-generation assumption on the fields. -/
theorem extend_killing_basis [CharZero E] (D : Derivation k E E) (x : ι → L)
    (hx : IsTranscendenceBasis E x) : ∃ d : Derivation k L L,
    (∀ c : E, d (algebraMap E L c) = algebraMap E L (D c)) ∧ ∀ i, d (x i) = 0 := by
  let R := MvPolynomial ι E
  let : Algebra R L := (aeval x).toRingHom.toAlgebra
  have : IsScalarTower E R L := .of_algebraMap_eq' (aeval x).comp_algebraMap.symm
  have : IsScalarTower k R L := IsScalarTower.to₁₃₄ k E R L
  let B := adjoin E (Set.range x)
  let e := hx.1.aevalEquivField.toRingEquiv
  let : Algebra R B := (e.toRingHom.comp (algebraMap R (FractionRing R))).toAlgebra
  have : IsFractionRing R B := IsFractionRing.of_algEquiv
    (AlgEquiv.ofRingEquiv (f := e) (fun _ ↦ rfl))
  have : IsScalarTower R B L := .of_algebraMap_eq fun r ↦
    (hx.1.aevalEquivField_algebraMap_apply_coe r).symm
  have := hx.isAlgebraic_field
  have : Algebra.FormallyEtale R B := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale B L := Algebra.FormallyEtale.of_isSeparable B L
  have : Algebra.FormallyEtale R L := Algebra.FormallyEtale.comp R B L
  obtain ⟨d,hd⟩ := (LocalDeriv.restriction_bijective k R L).surjective
    ((Algebra.linearMap R L).compDer (polynomialHorizontal D))
  have h (p : R) : d (aeval x p) = aeval x (polynomialHorizontal D p) := Derivation.congr_fun hd p
  exact ⟨d,fun c ↦ by simpa using h (C c), fun i ↦ by simpa using h (X i)⟩

/-- The old derivation extends even when it does not restrict to a
derivation of the original coordinate field. -/
theorem extend_field [CharZero E] (D : Derivation k E E) : ∃ d : Derivation k L L,
    ∀ c : E, d (algebraMap E L c) = algebraMap E L (D c) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis E L
  obtain ⟨d,hd,_⟩ := extend_killing_basis D ((↑) : s → L) hs
  exact ⟨d,hd⟩

/-- Kill one chosen transcendental parameter while extending the physical
coefficient derivation. In particular the parameter may be a uniformizer. -/
theorem extend_killing [CharZero E] (D : Derivation k E E) {t : L} (ht : Transcendental E t) :
    ∃ d : Derivation k L L, (∀ c : E, d (algebraMap E L c) = algebraMap E L (D c)) ∧ d t = 0 := by
  have hi : AlgebraicIndepOn E id ({t} : Set L) :=
    (algebraicIndependent_singleton_iff (⟨t, Set.mem_singleton t⟩ : ({t} : Set L))).mpr ht
  obtain ⟨s,hsub,hs⟩ := exists_isTranscendenceBasis_superset hi
  obtain ⟨d,hd,hx⟩ := extend_killing_basis D ((↑) : s → L) hs
  exact ⟨d,hd,hx ⟨t,hsub (Set.mem_singleton t)⟩⟩
end
end Audit104.JetDeform

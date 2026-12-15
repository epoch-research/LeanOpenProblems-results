import Submission.LowerCertificateAlgebra
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # Integral rational-function indeterminates

The generic field used for the integral certificate is the fraction field of
`ℤ[C]`.  Its coefficient variables are algebraically independent over `ℚ`.
-/

open MvPolynomial

namespace E571LowerCertificate

/-- The integral coefficient variables embedded in the fraction field. -/
noncomputable def integerGenericVariables (C : Type*) : C → CoefficientFraction ℤ C :=
  fun i => algebraMap (MvPolynomial C ℤ) (CoefficientFraction ℤ C) (MvPolynomial.X i)

/-- Algebraic independence over the rationals, not merely over the integers. -/
theorem integerGenericVariables_independent (C : Type*) :
    AlgebraicIndependent ℚ (integerGenericVariables C) := by
  classical
  let A := MvPolynomial C ℤ
  let Q := MvPolynomial C ℚ
  let K := CoefficientFraction ℤ C
  letI : Algebra A Q := MvPolynomial.algebraMvPolynomial
  let S : Submonoid A := (nonZeroDivisors ℤ).map (MvPolynomial.C : ℤ →+* A)
  letI : IsLocalization S Q := MvPolynomial.isLocalization (nonZeroDivisors ℤ) ℚ
  let φ : Q →ₐ[ℚ] K := MvPolynomial.aeval (integerGenericVariables C)
  have hcomp : φ.toRingHom.comp (algebraMap A Q) = algebraMap A K := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change φ (MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.C z)) =
        algebraMap A K (MvPolynomial.C z)
      simp [φ, A, K]
    · intro i
      change φ (MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X i)) =
        algebraMap A K (MvPolynomial.X i)
      rw [MvPolynomial.map_X]
      change MvPolynomial.aeval (integerGenericVariables C) (MvPolynomial.X i) = _
      rw [MvPolynomial.aeval_X]
      rfl
  have hφ : Function.Injective φ := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq S φ.toRingHom).mpr
    intro a b
    have hmap : Function.Injective (algebraMap A Q) := by
      change Function.Injective (MvPolynomial.map (algebraMap ℤ ℚ))
      exact MvPolynomial.map_injective _ (IsFractionRing.injective ℤ ℚ)
    have hK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
    have hcomp' (x : A) : φ (algebraMap A Q x) = algebraMap A K x :=
      RingHom.congr_fun hcomp x
    change algebraMap A Q a = algebraMap A Q b ↔
      φ (algebraMap A Q a) = φ (algebraMap A Q b)
    rw [hcomp', hcomp']
    exact hmap.eq_iff.trans hK.eq_iff.symm
  simpa [φ, Function.comp_def] using
    (MvPolynomial.algebraicIndependent_X C ℚ).map' (f := φ) hφ

/-- The same family in the algebraic closure. -/
noncomputable def integerClosureVariables (C : Type*) : C → CoefficientClosure ℤ C :=
  (algebraMap (CoefficientFraction ℤ C) (CoefficientClosure ℤ C)) ∘
    integerGenericVariables C

theorem integerClosureVariables_independent (C : Type*) :
    AlgebraicIndependent ℚ (integerClosureVariables C) := by
  exact (integerGenericVariables_independent C).map'
    (f := IsScalarTower.toAlgHom ℚ (CoefficientFraction ℤ C) (CoefficientClosure ℤ C))
    (FaithfulSMul.algebraMap_injective _ _)

#print axioms integerGenericVariables_independent
#print axioms integerClosureVariables_independent

end E571LowerCertificate

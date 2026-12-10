import Submission.Lower.Geometry.Projection

/-!
# A canonical algebraically closed generic coefficient field

The fraction field of the polynomial coefficient ring, followed by algebraic
closure, supplies a concrete generic coefficient tuple.  For the elimination
argument it is enough to prove finiteness of every rooted fiber at this one
tuple.  The main theorem also accepts any algebraically independent tuple in
any algebraically closed extension.
-/

noncomputable section

namespace Submission.Lower.Geometry

open MvPolynomial PrimeSpectrum

variable (k P : Type*) [Field k]

/-- An algebraically closed field containing a generic tuple indexed by `P`. -/
abbrev GenericField := AlgebraicClosure (FractionRing (MvPolynomial P k))

/-- The generic coefficient tuple. -/
def genericCoefficients : P → GenericField k P :=
  fun p => algebraMap (MvPolynomial P k) (GenericField k P) (X p)

theorem aeval_genericCoefficients :
    aeval (genericCoefficients k P) = IsScalarTower.toAlgHom k (MvPolynomial P k)
      (GenericField k P) := by
  ext p
  simp [genericCoefficients]

theorem genericCoefficients_independent : AlgebraicIndependent k (genericCoefficients k P) := by
  rw [algebraicIndependent_iff_injective_aeval, aeval_genericCoefficients]
  change Function.Injective (algebraMap (MvPolynomial P k) (GenericField k P))
  rw [IsScalarTower.algebraMap_eq (MvPolynomial P k) (FractionRing (MvPolynomial P k))]
  exact (RingHom.injective (algebraMap (FractionRing (MvPolynomial P k))
    (GenericField k P))).comp
      (IsFractionRing.injective (MvPolynomial P k) (FractionRing (MvPolynomial P k)))

variable {k P} {L : Type*} [Field L] [Algebra k L]

/-- Algebraic independence says precisely that the associated spectrum point
is the generic point of the polynomial ring. -/
theorem point_eq_generic_of_independent (c : P → L) (hc : AlgebraicIndependent k c) :
    point c = (⟨⊥, inferInstance⟩ : PrimeSpectrum (MvPolynomial P k)) := by
  apply PrimeSpectrum.ext
  exact (RingHom.injective_iff_ker_eq_bot (aeval (R := k) c).toRingHom).mp
    (algebraicIndependent_iff_injective_aeval.mp hc)

@[simp] theorem point_genericCoefficients :
    point (genericCoefficients k P) = (⟨⊥, inferInstance⟩ : PrimeSpectrum (MvPolynomial P k)) :=
  point_eq_generic_of_independent _ (genericCoefficients_independent k P)

end Submission.Lower.Geometry

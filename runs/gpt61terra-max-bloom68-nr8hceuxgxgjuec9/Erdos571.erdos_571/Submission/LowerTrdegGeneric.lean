import Submission.LowerTrdegField
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Generic coefficients over arbitrary fields

The standard indeterminates remain algebraically independent in the fraction
field of a multivariate polynomial ring. This supplies a generic coefficient
family without any characteristic, cardinality, or finiteness assumptions.
-/

namespace E571LowerTrdeg

/-- The canonical family of rational-function indeterminates. -/
noncomputable def genericVariables (F ι : Type*) [Field F] :
    ι → FractionRing (MvPolynomial ι F) :=
  fun i => algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))
    (MvPolynomial.X i)

/-- Generic coefficients exist for every index type over every field. -/
theorem genericVariables_independent (F ι : Type*) [Field F] :
    AlgebraicIndependent F (genericVariables F ι) := by
  exact (MvPolynomial.algebraicIndependent_X ι F).map'
    (f := IsScalarTower.toAlgHom F (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)))
    (IsFractionRing.injective _ _)

/-- Generic coefficients remain independent after any extension of their
rational function field, e.g. after passage to an algebraic closure. -/
theorem genericVariables_independent_in_extension (F ι E : Type*) [Field F] [Field E]
    [Algebra (FractionRing (MvPolynomial ι F)) E]
    [Algebra F E] [IsScalarTower F (FractionRing (MvPolynomial ι F)) E] :
    AlgebraicIndependent F
      (fun i => algebraMap (FractionRing (MvPolynomial ι F)) E (genericVariables F ι i)) := by
  exact (genericVariables_independent F ι).map'
    (f := IsScalarTower.toAlgHom F (FractionRing (MvPolynomial ι F)) E)
    (FaithfulSMul.algebraMap_injective _ _)

#print axioms genericVariables_independent
#print axioms genericVariables_independent_in_extension

end E571LowerTrdeg

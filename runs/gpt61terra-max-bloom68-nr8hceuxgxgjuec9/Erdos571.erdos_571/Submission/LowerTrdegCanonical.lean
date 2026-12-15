import Submission.LowerTrdegFinite

/-!
# A canonical algebraically closed generic-coefficient model

This instantiates the fibre finiteness theorem in the precise ambient field
used in Section 3: the algebraic closure of a rational function field in all
coefficient variables. The base field is arbitrary, not just `ℚ`.
-/

open Set Finset MvPolynomial

namespace E571LowerTrdeg

/-- Algebraic closure of the rational function field on a prescribed family of
coefficient indeterminates. -/
abbrev GenericClosure (F C : Type*) [Field F] :=
  AlgebraicClosure (FractionRing (MvPolynomial C F))

/-- The coefficient indeterminates embedded into the canonical algebraically
closed generic field. -/
noncomputable def closureVariables (F C : Type*) [Field F] : C → GenericClosure F C :=
  fun i => algebraMap (FractionRing (MvPolynomial C F)) (GenericClosure F C)
    (genericVariables F C i)

/-- The embedded generic coefficients are algebraically independent. -/
theorem closureVariables_independent (F C : Type*) [Field F] :
    AlgebraicIndependent F (closureVariables F C) := by
  exact genericVariables_independent_in_extension F C (GenericClosure F C)

open Classical in
/-- With canonical generic coefficients over an algebraically closed field,
every injective rooted-copy fibre is finite at any sufficient degree. -/
theorem canonical_generic_host_rooted_copies_finite
    (F W : Type*) [Field F] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b d : ℕ) (hb : G.edgeFinset.card = b)
    (root : W → Tagged b (GenericClosure F (↥U × Monomial (Fin b ⊕ Fin b) d)))
    (hdegree : (b * (rootIndices U).card + 1) * b ≤ d + 1) :
    (rootedCopySet G U b d
      (closureVariables F (↥U × Monomial (Fin b ⊕ Fin b) d)) root).Finite := by
  exact generic_host_rooted_copies_finite G U hbalanced b d hb
    (closureVariables F _) (closureVariables_independent F _) root hdegree

open Classical in
/-- Canonical algebraically closed generic field, at the exact degree of the
note: `D = (b*r + 1)*b - 1`. -/
theorem canonical_generic_host_rooted_copies_finite_fixed_degree
    (F W : Type*) [Field F] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b : ℕ) (hb : G.edgeFinset.card = b)
    (root : W → Tagged b (GenericClosure F (↥U × Monomial (Fin b ⊕ Fin b)
      ((b * (rootIndices U).card + 1) * b - 1)))) :
    (rootedCopySet G U b ((b * (rootIndices U).card + 1) * b - 1)
      (closureVariables F _) root).Finite := by
  apply canonical_generic_host_rooted_copies_finite F W G U hbalanced b _ hb root
  omega

#print axioms closureVariables_independent
#print axioms canonical_generic_host_rooted_copies_finite
#print axioms canonical_generic_host_rooted_copies_finite_fixed_degree

end E571LowerTrdeg

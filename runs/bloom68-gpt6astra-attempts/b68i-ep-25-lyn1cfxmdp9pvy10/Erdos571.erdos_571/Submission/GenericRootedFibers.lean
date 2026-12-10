import Submission.GenericRootedFiniteness
import Submission.GenericConstructibleFibers

/-!
# Uniformly bounded rooted fibers outside one coefficient hypersurface

For a finite balanced rooted graph with a chosen Boolean coloring, put
`a = Fintype.card U`, `b = F.edgeCount`, and `r = Fintype.card R`. The canonical
degree is `F.genericRootedDegree = (b * r + 1) * b`.

## Stable final API

* `RootedGraph.generic_rootFiber_finite`: algebraically independent coefficient
  tuples have finite fibers at every root tuple, at the canonical degree.
* `RootedGraph.exists_rootFiber_bound_polynomial`: one orientation, with a
  positive uniform bound and a nonzero polynomial in the coefficient variables.
* `RootedGraph.exists_rootFiber_bound_polynomial_both_orientations`: the same
  conclusion simultaneously for `F.orientBicoloring fc s`, for every `s : Bool`.
* The two `..._of_degree_ge` variants allow any degree at least the canonical one.

The hypotheses `1 ≤ a` and `a ≤ b`, used later for the extremal construction,
are not necessary here. No connectedness or nonempty-root hypothesis is needed
for the two specified orientations. The polynomial is over the fixed ambient
algebraically closed field; its coefficients are not claimed to descend to the
base field. No finite-field probability estimate is included in this module.
-/

namespace Erdos571Proof
namespace RootedGraph

open MvPolynomial

variable {R U k K : Type*} [Fintype R] [Fintype U]
  [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  (F : RootedGraph R U)

/-- One nonzero coefficient polynomial ensures uniformly finite rooted fibers
in a fixed orientation, for any degree at least `(b * r + 1) * b`. -/
theorem exists_rootFiber_bound_polynomial_of_degree_ge
    (fc : F.Bicoloring) (hF : F.Balanced)
    (hK : Cardinal.aleph0 ≤ Algebra.trdeg k K)
    {d : ℕ} (hd : F.genericRootedDegree ≤ d) :
    ∃ C : ℕ, ∃ P : MvPolynomial
      (PolynomialCoeffIndex (Fintype.card U) (2 * F.edgeCount) d) K,
      1 ≤ C ∧ P ≠ 0 ∧
        ∀ c : PolynomialCoeffIndex (Fintype.card U) (2 * F.edgeCount) d → K,
          eval c P ≠ 0 → ∀ w : R → Fin F.edgeCount → K,
            (F.rootFiber fc (Fintype.card U) F.edgeCount d c w).Finite ∧
              (F.rootFiber fc (Fintype.card U) F.edgeCount d c w).ncard ≤ C := by
  have hfamily := F.isPointConstructible_rootFiberFamily (K := K)
    fc (Fintype.card U) F.edgeCount d
  have hfinite (c : PolynomialCoeffIndex (Fintype.card U) (2 * F.edgeCount) d → K)
      (hc : AlgebraicIndependent k c) (w : R × Fin F.edgeCount → K) :
      (pointFiber (F.rootFiberFamily fc (Fintype.card U) F.edgeCount d)
        (Sum.elim c w)).Finite :=
    (F.pointFiber_rootFiberFamily_finite_iff fc c (Function.curry w)).mpr
      (F.rootFiber_finite_of_algebraicIndependent fc hF hK hd c hc (Function.curry w))
  obtain ⟨C, P, hC, hP, hbound⟩ :=
    hfamily.exists_uniform_fiber_bound_polynomial hK hfinite
  refine ⟨C, P, hC, hP, fun c hc w => ?_⟩
  have h := hbound c hc (Function.uncurry w)
  refine ⟨(F.pointFiber_rootFiberFamily_finite_iff fc c w).mp h.1, ?_⟩
  simpa only [F.pointFiber_rootFiberFamily_ncard] using h.2

/-- A positive uniform bound for all roots in a fixed orientation, away from
one nonzero coefficient polynomial, at the canonical degree. -/
theorem exists_rootFiber_bound_polynomial
    (fc : F.Bicoloring) (hF : F.Balanced)
    (hK : Cardinal.aleph0 ≤ Algebra.trdeg k K) :
    ∃ C : ℕ, ∃ P : MvPolynomial
      (PolynomialCoeffIndex (Fintype.card U) (2 * F.edgeCount) F.genericRootedDegree) K,
      1 ≤ C ∧ P ≠ 0 ∧
        ∀ c : PolynomialCoeffIndex (Fintype.card U) (2 * F.edgeCount)
          F.genericRootedDegree → K,
          eval c P ≠ 0 → ∀ w : R → Fin F.edgeCount → K,
            (F.rootFiber fc (Fintype.card U) F.edgeCount F.genericRootedDegree c w).Finite ∧
              (F.rootFiber fc (Fintype.card U) F.edgeCount F.genericRootedDegree c w).ncard ≤ C :=
  F.exists_rootFiber_bound_polynomial_of_degree_ge fc hF hK le_rfl

/-- Both global orientations are controlled by the product of their two
nonzero bad-locus polynomials and the maximum of their two bounds. -/
theorem exists_rootFiber_bound_polynomial_both_orientations_of_degree_ge
    (fc : F.Bicoloring) (hF : F.Balanced)
    (hK : Cardinal.aleph0 ≤ Algebra.trdeg k K)
    {d : ℕ} (hd : F.genericRootedDegree ≤ d) :
    ∃ C : ℕ, ∃ P : MvPolynomial
      (PolynomialCoeffIndex (Fintype.card U) (2 * F.edgeCount) d) K,
      1 ≤ C ∧ P ≠ 0 ∧
        ∀ c : PolynomialCoeffIndex (Fintype.card U) (2 * F.edgeCount) d → K,
          eval c P ≠ 0 → ∀ s : Bool, ∀ w : R → Fin F.edgeCount → K,
            (F.rootFiber (F.orientBicoloring fc s)
              (Fintype.card U) F.edgeCount d c w).Finite ∧
            (F.rootFiber (F.orientBicoloring fc s)
              (Fintype.card U) F.edgeCount d c w).ncard ≤ C := by
  obtain ⟨C₀, P₀, hC₀, hP₀, h₀⟩ :=
    F.exists_rootFiber_bound_polynomial_of_degree_ge fc hF hK hd
  obtain ⟨C₁, P₁, _, hP₁, h₁⟩ :=
    F.exists_rootFiber_bound_polynomial_of_degree_ge (F.flipBicoloring fc) hF hK hd
  refine ⟨max C₀ C₁, P₀ * P₁, hC₀.trans (le_max_left _ _),
    mul_ne_zero hP₀ hP₁, fun c hc s w => ?_⟩
  have he : eval c P₀ ≠ 0 ∧ eval c P₁ ≠ 0 := by
    exact mul_ne_zero_iff.mp (by simpa only [map_mul] using hc)
  cases s with
  | false =>
    have h := h₀ c he.1 w
    exact ⟨h.1, h.2.trans (le_max_left _ _)⟩
  | true =>
    have h := h₁ c he.2 w
    exact ⟨h.1, h.2.trans (le_max_right _ _)⟩

/-- **Final two-orientation API.** At degree `(b * r + 1) * b`, there are a
positive constant `C` and a nonzero coefficient polynomial `P` such that
`P(c) ≠ 0` makes every rooted fiber finite of cardinality at most `C`, in both
orientations of the chosen bipartition and for every root tuple. -/
theorem exists_rootFiber_bound_polynomial_both_orientations
    (fc : F.Bicoloring) (hF : F.Balanced)
    (hK : Cardinal.aleph0 ≤ Algebra.trdeg k K) :
    ∃ C : ℕ, ∃ P : MvPolynomial
      (PolynomialCoeffIndex (Fintype.card U) (2 * F.edgeCount) F.genericRootedDegree) K,
      1 ≤ C ∧ P ≠ 0 ∧
        ∀ c : PolynomialCoeffIndex (Fintype.card U) (2 * F.edgeCount)
          F.genericRootedDegree → K,
          eval c P ≠ 0 → ∀ s : Bool, ∀ w : R → Fin F.edgeCount → K,
            (F.rootFiber (F.orientBicoloring fc s) (Fintype.card U) F.edgeCount
              F.genericRootedDegree c w).Finite ∧
            (F.rootFiber (F.orientBicoloring fc s) (Fintype.card U) F.edgeCount
              F.genericRootedDegree c w).ncard ≤ C :=
  F.exists_rootFiber_bound_polynomial_both_orientations_of_degree_ge fc hF hK le_rfl

end RootedGraph
end Erdos571Proof

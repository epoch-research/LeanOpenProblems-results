import Submission.Lower.Generic.Presentation
import Submission.Lower.Generic.Interpolation

/-!
# Endpoint polynomials and the fixed graph presentation

This is a small deterministic interface for subsequent finite-field counting:
the coefficient index, actual endpoint polynomial, its box-degree bound, and
its exact agreement with the graph equations. Probability estimates are not
part of this module.
-/

noncomputable section

namespace Submission.Lower.Generic

open Erdos571.Rooted MvPolynomial

variable (F : Graph) {K : Type*} [Field K]

/-- One of the `a` independently parameterized polynomials in `2*b` variables. -/
def edgePolynomial (coeff : Coeff F → K) (i : Fin F.a) : MvPolynomial (EndpointCoord F) K :=
  boxPolynomial (degree F) (fun m => coeff (i, m))

@[simp] theorem eval_edgePolynomial (coeff : Coeff F → K) (i : Fin F.a)
    (z : EndpointCoord F → K) :
    eval z (edgePolynomial F coeff i) = polynomialValue F coeff i z :=
  eval_boxPolynomial (degree F) (fun m => coeff (i, m)) z

theorem edgePolynomial_mem_restrictDegree (coeff : Coeff F → K) (i : Fin F.a) :
    edgePolynomial F coeff i ∈ restrictDegree (EndpointCoord F) K (degree F) :=
  boxPolynomial_mem_restrictDegree (degree F) (fun m => coeff (i, m))

theorem degreeOf_edgePolynomial_le (coeff : Coeff F → K) (i : Fin F.a)
    (j : EndpointCoord F) : (edgePolynomial F coeff i).degreeOf j ≤ degree F :=
  degreeOf_boxPolynomial_le (degree F) (fun m => coeff (i, m)) j

end Submission.Lower.Generic

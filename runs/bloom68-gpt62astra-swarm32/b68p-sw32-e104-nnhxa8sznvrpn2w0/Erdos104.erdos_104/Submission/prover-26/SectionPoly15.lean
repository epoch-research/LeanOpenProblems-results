import Mathlib
/-! Denominator-cleared substitution of a translated reciprocal into a single polynomial. -/
open Polynomial Finset
namespace Erdos104.Section
noncomputable section
variable {R S : Type*}
/-- `t^deg(p) * p(X+1/t)` without division. -/
def tilt [CommSemiring R] (p : R[X]) (t : R) : R[X] :=
  ∑ j ∈ range (p.natDegree+1), C (p.coeff j) * (X*C t+1)^j * C t^(p.natDegree-j)
end
end Erdos104.Section

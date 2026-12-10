import Submission.HN.Basic

namespace HN
open MeasureTheory Real
open scoped RealInnerProductSpace Topology

noncomputable def circ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) (R : ℝ) (x : Plane) : E := Real.circleAverage f x R

noncomputable def circleSymbol (R : ℝ) (ξ : Plane) : ℂ :=
  circ (fun t ↦ Complex.exp (((2 * Real.pi * (@inner ℝ Plane _ t ξ) : ℝ) : ℂ) * Complex.I)) R 0

noncomputable def cutWeight (q : Ink → Plane → ℝ) (δ : ℝ) (i : Ink) (z : Plane) : ℝ :=
  max 0 (1 - q i z / δ)

end HN

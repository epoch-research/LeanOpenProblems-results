import Submission.Realization

namespace Erdos571

/-- `β` is the degree exponent (the edge exponent minus one). -/
def RealizesDegree (β : ℝ) : Prop :=
  ∃ P : Template, 0 < Fintype.card P.U ∧ 0 < Fintype.card P.E ∧
    Fintype.card P.U ≤ Fintype.card P.E ∧
    β = 1 - (Fintype.card P.U : ℝ) / Fintype.card P.E ∧ Upper P β

end Erdos571

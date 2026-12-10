import Submission.Parts

/-! The exact quantifier in `Submission.Spec` is equivalent to the usual global linear bound. -/

namespace Audit184
open SimpleGraph Filter E184Base
open scoped Classical
universe u

/-- A permitted decomposition with at most `b` parts. -/
abbrev Fits {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (b : ℝ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧ (D.card : ℝ) ≤ b

end Audit184

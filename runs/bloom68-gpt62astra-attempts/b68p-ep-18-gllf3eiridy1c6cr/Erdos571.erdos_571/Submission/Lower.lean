import Submission.E571LowerFields
import Submission.E571LowerOrders

/-! # A lower bound for disjoint rooted powers

Write `a` for the number of nonroots and `b` for the number of edges. Over large
binary fields of size `q`, a graph of a polynomial map has `2*q^b` vertices and
`q^(2*b-a)` edges. To forbid a pure power, it suffices to bound the set of vectors
of one distinguished nonroot in any collection of copies disjoint off the roots.

`E571Lower.power_field_orders` obtains this bound by interpolating one separating
block of coefficients, then applying the polynomial chart and grid bounds.
`E571Lower.lower_of_field_orders` transfers it to all large orders by the
antitonicity of the normalized extremal number.
-/

namespace E571
open scoped Classical in
/-- Extremal lower bound for a single power formed by gluing copies along independent roots. -/
theorem power_lower {R U : Type} [Fintype R] [Fintype U] [Nonempty U]
    (T : SimpleGraph (R ⊕ U)) (hroot : ∀ r s : R, ¬T.Adj (.inl r) (.inl s))
    (hab : Fintype.card U ≤ T.edgeFinset.card) :
    ∃ p : ℕ, Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (n:ℝ) ^ (2 - (Fintype.card U:ℝ)/(T.edgeFinset.card:ℝ)))
      (fun n : ℕ => (SimpleGraph.extremalNumber n (E571Lower.purePower T p) : ℝ)) := by
  obtain ⟨p,N,h⟩ := E571Lower.power_field_orders T hroot hab
  exact ⟨p, E571Lower.lower_of_field_orders (s := 2) _ (by decide) hab
    (Fintype.card_pos.trans_le hab) h⟩

end E571

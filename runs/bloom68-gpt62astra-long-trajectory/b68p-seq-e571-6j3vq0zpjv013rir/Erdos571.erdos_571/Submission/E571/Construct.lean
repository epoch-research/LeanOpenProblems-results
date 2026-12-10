import Submission.E571.ConstructBase
import Submission.E571.ConstructUpper
import Submission.E571.ConstructConnected

/-! # The singleton construction for Erdős 571

`base` is the marked edge, and `subst R k` is the marked two-apex subdivision. The two free
counts are `subst_a` and `subst_b`. `powerIso` identifies the actual glued graph, and
`subst_power_upper` accepts exactly the `LayoutForces` interface. `subst_power_connected`
needs just one edge of the old power and a positive length.
-/
namespace E571.Construct
open SimpleGraph

/-- The two cases of the old coloring, separate from the old colors used to attach the spokes. -/
theorem subst_side_old_of_even (R : Rooted) {k : ℕ} (hk : Even k) (v : R.P.V) :
    (subst R k).P.side (old v) = false := by
  change (R.P.side v && parity k) = false
  simp [parity,Nat.even_iff.mp hk]

theorem subst_side_old_of_odd (R : Rooted) {k : ℕ} (hk : Odd k) (v : R.P.V) :
    (subst R k).P.side (old v) = R.P.side v := by
  change (R.P.side v && parity k) = R.P.side v
  simp [parity,Nat.odd_iff.mp hk]

/-- The orientation fields of any constructed pattern certify ordinary graph bipartiteness. -/
theorem graph_isBipartite (P : Pattern) : P.graph.IsBipartite := by
  apply isBipartite_iff_exists_isBipartiteWith.mpr
  refine ⟨{v | P.side v = false},{v | P.side v = true},?_⟩
  constructor
  · apply Set.disjoint_left.mpr
    intro v hv hw
    change P.side v = false at hv; change P.side v = true at hw
    exact Bool.noConfusion (hv.symm.trans hw)
  · rintro v w ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact Or.inl ⟨P.side_a e,P.side_b e⟩
    · exact Or.inr ⟨P.side_b e,P.side_a e⟩

end E571.Construct

namespace E571
export Construct (base subst base_a base_b baseStarIso base_power_connected base_power_edge
  base_power_upper subst_a subst_b powerIso subst_power_contained subst_power_upper
  subst_power_connected subst_power_edge hasEdge_iff power_edge_of_edge graph_isBipartite)
end E571

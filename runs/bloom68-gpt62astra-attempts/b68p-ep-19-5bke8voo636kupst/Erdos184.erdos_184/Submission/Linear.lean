import Submission.ApproxPacking
import Submission.Bulk
import Submission.ClosingPackets
import Submission.Collapse
import Submission.Dense
import Submission.General
import Submission.Portal
import Submission.Reserve
import Submission.SecondaryBounds
import Submission.VertexReserve

/-! # A linear bound for cycle and single-edge partitions

`linear_cost` assembles the estimates for graphs with natural-number vertex labels.

* In each dense cluster, contract its low-external-degree vertices to a portal, keeping
  the odd incidences. `Portal` lifts a cycle visiting the portal without splitting it;
  `ClosingPackets` handles the paired incidences and internal edges. `Bulk` iterates this
  over disjoint clusters.
* For the dense minimum-degree case, reserve a sparse set of edges preserving cluster cuts.
  Partially pack what remains (`ApproxPacking`), then contract away all but the high-degree
  vertices of the remainder. The small quotient and unused sparse reserve both cost only
  linearly many pieces (`Dense`).
* In the general case, nested degree cores supply a buffer for the vertices being retired.
  Their size pays for dense cleanup. The quotient is sparse enough to split at sublinear
  cost and vertex duplication; these errors are summable over the recursion (`General`).
-/

namespace EG

theorem linear_cost : ∃ C : ℝ, ∀ (S : Vert) (E : Edges), On S E →
    (cost E : ℝ) ≤ C * S.card := by
  have bulk := bulk_of_collapse (collapse_of_tools portal_proved cherry_proved matching_proved)
  have approx := approx_of_vertex_reserve vertex_reserve_proved
  exact general_of_tools bulk (dense_of_tools bulk approx reserve_proved sparse_proved rough_proved)

end EG

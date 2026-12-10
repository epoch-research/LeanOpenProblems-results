import Submission.Small
import Submission.BipResult

namespace EG184
open SimpleGraph

/-- The linear bound for arbitrary bipartite graphs, including odd-degree vertices. -/
theorem bip_bound_two (V : Type*) [Fintype V] : BipBound V 2 := by
  classical
  exact Erdos184.Bip.bip_covered_using (fun G ↦ covered_card_edges G)
    (fun h k hd ↦ Covered.sup h k hd)

end EG184

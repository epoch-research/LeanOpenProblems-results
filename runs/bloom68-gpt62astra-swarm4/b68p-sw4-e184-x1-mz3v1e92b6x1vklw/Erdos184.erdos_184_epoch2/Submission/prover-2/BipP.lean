import Submission.Parts
import Submission.BipBound

/-! The bipartite cycle-or-edge decomposition bound in terms of the packing number `P`. -/

namespace Erdos184

universe u

/-- Every bipartite graph can be charged at most two parts per vertex. -/
theorem Packing.bipartitePBound_two : Packing.BipartitePBound.{u} 2 :=
  Packing.bipartitePBound_of_decompositions_nat (B := 2) (fun G hb ↦ BipBound.cycles_or_edges G hb)

end Erdos184

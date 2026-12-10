import Submission.BipBound
import Submission.CostBasic
import Submission.CostBridge
import Submission.ReadyDefs

/-! # The bipartite cost bound from a cycle-or-edge decomposition -/

namespace EG184

universe u

/-- A finite graph with a Boolean two-coloring has cost at most twice its vertex count. -/
theorem bip_cost_law : BipCostLaw.{u} := by
  intro V _ _ G hbip
  obtain ⟨D, hD, hcard⟩ :=
    (exists_parts_card_le_iff G _).mpr (exists_bip_decomposition G hbip)
  exact (cost_le hD).trans hcard

end EG184

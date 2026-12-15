import Submission.Flag7Groups
import Submission.Flag7Checks.G090V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 91, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G091V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 91) 0 = -16769024288058260021458007599963063047402407765125123478737743998011901745792 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 91) = (-3 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 91).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G091V0

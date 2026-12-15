import Submission.Flag7Groups
import Submission.Flag7Checks.G063V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 64, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G064V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 64) 0 = -9866508799431066028914606644200738554600119558614829213128764298359484021440 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 64) = (-29 : ℚ) / 350 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 64).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G064V0

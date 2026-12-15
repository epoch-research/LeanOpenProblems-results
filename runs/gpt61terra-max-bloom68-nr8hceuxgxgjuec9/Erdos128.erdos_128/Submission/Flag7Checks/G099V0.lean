import Submission.Flag7Groups
import Submission.Flag7Checks.G097V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 99, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G099V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 99) 0 = -7737640121677358937796730011981769925252964522031700879755264123130528697344 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 99) = (-89 : ℚ) / 2800 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 99).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G099V0

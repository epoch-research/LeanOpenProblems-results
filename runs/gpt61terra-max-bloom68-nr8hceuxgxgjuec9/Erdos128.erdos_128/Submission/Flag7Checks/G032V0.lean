import Submission.Flag7Groups
import Submission.Flag7Checks.G031V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 32, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G032V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 32) 0 = 375946712652750041723717437161000674703861842925898938060158537452521977216 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 32) = (1 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 32).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G032V0

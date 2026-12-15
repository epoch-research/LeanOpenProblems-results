import Submission.Flag7Groups
import Submission.Flag7Checks.G012V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 13, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G013V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 13) 0 = 14760305955673289462977755381237318535961559350277595258268847077227490149632 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 13) = (2 : ℚ) / 35 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 13).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G013V0

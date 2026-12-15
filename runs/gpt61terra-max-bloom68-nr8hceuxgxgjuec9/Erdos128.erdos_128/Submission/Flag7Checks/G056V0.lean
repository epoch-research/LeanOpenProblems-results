import Submission.Flag7Groups
import Submission.Flag7Checks.G055V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 56, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G056V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 56) 0 = 5975863158443505473755321720479157366563689750612372252035339834388254466112 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 56) = (9 : ℚ) / 200 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 56).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G056V0

import Submission.Flag7Groups
import Submission.Flag7Checks.G059V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 60, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G060V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 60) 0 = -12284214458840820534339430919238465742431079126439566598653869857692648397568 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 60) = (-1 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 60).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G060V0

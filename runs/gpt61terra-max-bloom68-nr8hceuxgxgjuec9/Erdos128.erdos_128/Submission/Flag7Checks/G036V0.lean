import Submission.Flag7Groups
import Submission.Flag7Checks.G035V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 36, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G036V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 36) 0 = -2575224802815831303628842479854966295617487520075047454178281852538002787968 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 36) = (6 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 36).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G036V0

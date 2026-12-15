import Submission.Flag7Groups
import Submission.Flag7Checks.G058V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 59, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G059V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 59) 0 = -16611143758328458260934102798099411160280263122704563899330339647485045651712 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 59) = (-2 : ℚ) / 25 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 59).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G059V0

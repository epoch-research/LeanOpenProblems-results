import Submission.Flag7Groups
import Submission.Flag7Checks.G084V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 85, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G085V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 85) 0 = 5767513357797423305839205054989236790930833377981591557313484957930037837824 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 85) = (18 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 85).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G085V0

import Submission.Flag7Groups
import Submission.Flag7Checks.G099V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 100, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G100V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 100) 0 = 972805084752908840151701019974197710375508473815105775598949636594867721600 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 100) = (3 : ℚ) / 400 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 100).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G100V0

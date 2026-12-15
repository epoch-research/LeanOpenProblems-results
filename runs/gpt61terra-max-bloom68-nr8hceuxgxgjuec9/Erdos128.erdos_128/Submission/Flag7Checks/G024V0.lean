import Submission.Flag7Groups
import Submission.Flag7Checks.G023V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 24, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G024V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 24) 0 = -11880908794026816485249999561711567631690005050544714071161148625766375173376 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 24) = (-3 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 24).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G024V0

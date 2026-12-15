import Submission.Flag7Groups
import Submission.Flag7Checks.G030V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 31, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G031V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 31) 0 = 3571682180055017961236070207905250946811965336843646827252753115521270480896 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 31) = (16 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 31).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G031V0

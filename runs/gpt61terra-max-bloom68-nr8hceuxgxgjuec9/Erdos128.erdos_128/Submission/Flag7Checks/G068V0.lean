import Submission.Flag7Groups
import Submission.Flag7Checks.G066V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 68, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G068V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 68) 0 = -6222252662864429967546115961550432154302243223309527303543564758925050157888 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 68) = (79 : ℚ) / 2800 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 68).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G068V0

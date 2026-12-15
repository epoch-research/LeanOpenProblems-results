import Submission.Flag7Groups
import Submission.Flag7Checks.G075V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 76, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G076V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 76) 0 = -6680515364530811548874349971447733065186636171379488752300086914648654237184 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 76) = (12 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 76).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G076V0

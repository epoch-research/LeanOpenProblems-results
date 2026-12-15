import Submission.Flag7Groups
import Submission.Flag7Checks.G060V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 61, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G061V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 61) 0 = 18900841081467178145688063273947946768633031016524229681799735058006563540480 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 61) = (2 : ℚ) / 25 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 61).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G061V0

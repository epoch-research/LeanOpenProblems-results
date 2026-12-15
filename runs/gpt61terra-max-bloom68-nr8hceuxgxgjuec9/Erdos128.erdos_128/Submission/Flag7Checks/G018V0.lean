import Submission.Flag7Groups
import Submission.Flag7Checks.G017V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 18, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G018V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 18) 0 = 4544606341999997157214750802298434308534464363519589254356942801491929781888 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 18) = (1 : ℚ) / 70 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 18).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G018V0

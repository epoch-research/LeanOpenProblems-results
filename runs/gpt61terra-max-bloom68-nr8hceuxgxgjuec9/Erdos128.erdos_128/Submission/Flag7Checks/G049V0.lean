import Submission.Flag7Groups
import Submission.Flag7Checks.G048V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 49, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G049V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 49) 0 = 17118550878254215216684996947951102894216985849675618031597861444015936719872 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 49) = (2 : ℚ) / 35 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 49).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G049V0

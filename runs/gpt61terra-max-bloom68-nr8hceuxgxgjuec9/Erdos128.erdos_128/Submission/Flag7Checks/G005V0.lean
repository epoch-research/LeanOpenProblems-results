import Submission.Flag7Groups
import Submission.Flag7Checks.G004V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 5, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G005V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 5) 0 = 1211491326723269264126061357415397072105291089185292420961172495359192530944 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 5) = (2 : ℚ) / 35 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 5).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G005V0

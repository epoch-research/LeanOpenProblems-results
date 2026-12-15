import Submission.Flag7Groups
import Submission.Flag7Checks.G011V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 12, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G012V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 12) 0 = 8946041958214005685768271808209993027518065363858917365961159964496575809280 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 12) = (1 : ℚ) / 70 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 12).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G012V0

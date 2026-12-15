import Submission.Flag7Groups
import Submission.Flag7Checks.G043V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 44, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G044V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 44) 0 = 11534067050144020111178707030276164645068151132940885299503509424327985307872 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 44) = (47 : ℚ) / 1400 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 44).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G044V0

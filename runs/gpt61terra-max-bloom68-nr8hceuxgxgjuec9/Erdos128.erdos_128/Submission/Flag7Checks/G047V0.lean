import Submission.Flag7Groups
import Submission.Flag7Checks.G046V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 47, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G047V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 47) 0 = -10587423647473820137248128745076722737870586740119512593781549564651388043424 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 47) = (-17 : ℚ) / 350 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 47).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G047V0

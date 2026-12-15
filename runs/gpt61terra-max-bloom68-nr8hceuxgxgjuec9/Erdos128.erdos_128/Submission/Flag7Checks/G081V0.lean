import Submission.Flag7Groups
import Submission.Flag7Checks.G080V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 81, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G081V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 81) 0 = -7484554945758513946758736890684618984475964793282123008229519459544670685376 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 81) = (39 : ℚ) / 1400 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 81).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G081V0

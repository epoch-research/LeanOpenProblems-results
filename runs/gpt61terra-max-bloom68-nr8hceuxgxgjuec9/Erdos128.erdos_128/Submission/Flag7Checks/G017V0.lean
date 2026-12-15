import Submission.Flag7Groups
import Submission.Flag7Checks.G016V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 17, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G017V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 17) 0 = -1448387206157202992661753928780449486598839138775125863978987805600542213856 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 17) = (8 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 17).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G017V0

import Submission.Flag7Groups
import Submission.Flag7Checks.G093V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 94, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G094V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 94) 0 = -8535574661511378958863341615840755504206735896086991972059540891482736699392 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 94) = (13 : ℚ) / 200 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 94).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G094V0

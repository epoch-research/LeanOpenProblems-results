import Submission.Flag7Groups
import Submission.Flag7Checks.G053V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 54, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G054V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 54) 0 = 4111769828224576197709871400075241247467887710113112885383534603319597838720 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 54) = (-1 : ℚ) / 50 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 54).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G054V0

import Submission.Flag7Groups
import Submission.Flag7Checks.G050V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 51, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G051V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 51) 0 = 3429943549895330942214247565448740516260120851674693799377691118567970808192 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 51) = (3 : ℚ) / 70 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 51).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G051V0

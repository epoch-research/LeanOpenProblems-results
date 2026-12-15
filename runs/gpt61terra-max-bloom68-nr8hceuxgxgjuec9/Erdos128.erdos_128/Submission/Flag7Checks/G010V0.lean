import Submission.Flag7Groups
import Submission.Flag7Checks.G009V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 10, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G010V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 10) 0 = -5801941379607815222392041575010197604025232160906795493541770565811806091712 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 10) = (3 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 10).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G010V0

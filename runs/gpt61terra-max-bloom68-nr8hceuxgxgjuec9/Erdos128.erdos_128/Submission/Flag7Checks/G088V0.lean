import Submission.Flag7Groups
import Submission.Flag7Checks.G087V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 88, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G088V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 88) 0 = 7741762118343516513190807837071614899012159695998341701182815902868924058240 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 88) = (1 : ℚ) / 25 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 88).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G088V0

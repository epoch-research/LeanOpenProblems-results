import Submission.Flag7Groups
import Submission.Flag7Checks.G101V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 102, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G102V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 102) 0 = -9891810516508653914680901214982481951401870804426369875072409619681486321664 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 102) = (1 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 102).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G102V0

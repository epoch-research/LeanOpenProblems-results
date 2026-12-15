import Submission.Flag7Groups
import Submission.Flag7Checks.G102V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 103, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G103V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 103) 0 = 20558007292631418443114637554851339164710705185928962444600316691932243372160 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 103) = (-2 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 103).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G103V0

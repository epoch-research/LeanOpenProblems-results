import Submission.Flag7Groups
import Submission.Flag7Checks.G097V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 98, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G098V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 98) 0 = -70669108237325131137313314108598107454019439644165340350837426089495305200256 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 98) = (-1 : ℚ) / 50 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 98).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G098V0

import Submission.Flag7Groups
import Submission.Flag7Checks.G047V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 48, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G048V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 48) 0 = -1249676934021459594346161440938663160712339452626218338702306708716772266320 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 48) = (1 : ℚ) / 70 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 48).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G048V0

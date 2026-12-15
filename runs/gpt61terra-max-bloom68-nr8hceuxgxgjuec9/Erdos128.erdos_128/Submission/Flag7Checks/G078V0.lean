import Submission.Flag7Groups
import Submission.Flag7Checks.G077V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 78, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G078V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 78) 0 = -3512630210988772939941385600655059289434487300729117973098559162707540431872 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 78) = (-4 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 78).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G078V0

import Submission.Flag7Groups
import Submission.Flag7Checks.G103V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 104, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G104V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 104) 0 = -21226477672259066398474386555762720800208319090074113668356579392724017149440 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 104) = (-29 : ℚ) / 350 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 104).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G104V0

import Submission.Flag7Groups
import Submission.Flag7Checks.G057V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 58, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G058V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 58) 0 = -24497952976681712838068044010352956304289912600067116037887331420775497464512 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 58) = (-17 : ℚ) / 350 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 58).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G058V0

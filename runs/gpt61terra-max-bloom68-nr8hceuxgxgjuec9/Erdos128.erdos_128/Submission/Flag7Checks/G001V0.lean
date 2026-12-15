import Submission.Flag7Groups

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 1, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G001V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 1) 0 = 1954512849032707638488933651378052032761089212970602032051285524480000000000 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 1) = (2 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 1).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G001V0

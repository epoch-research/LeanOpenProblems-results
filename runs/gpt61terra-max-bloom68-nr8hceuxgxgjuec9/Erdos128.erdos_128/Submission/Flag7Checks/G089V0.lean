import Submission.Flag7Groups
import Submission.Flag7Checks.G088V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 89, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G089V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 89) 0 = 12174512827319375307660312763704275222566113888832498190382630329536289791104 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 89) = (24 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 89).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G089V0

import Submission.Flag7Groups
import Submission.Flag7Checks.G003V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 4, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G004V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 4) 0 = 1042902366156108564398731179592920630562333614194965139824300728907585690368 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 4) = (8 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 4).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G004V0

import Submission.Flag7Groups
import Submission.Flag7Checks.G056V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 57, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G057V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 57) 0 = 2134327961305616290964639982535834541681235337773203617812419894615150903040 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 57) = (27 : ℚ) / 1400 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 57).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G057V0

import Submission.Flag7Groups
import Submission.Flag7Checks.G044V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 46, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G046V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 46) 0 = 5594404223842321469519317486129852008965808835320148847282155497609997368720 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 46) = (1 : ℚ) / 400 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 46).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G046V0

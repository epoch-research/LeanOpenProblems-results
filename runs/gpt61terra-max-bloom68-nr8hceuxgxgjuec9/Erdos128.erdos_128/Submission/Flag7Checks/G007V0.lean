import Submission.Flag7Groups
import Submission.Flag7Checks.G005V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 7, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G007V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 7) 0 = 3280510195243280124670446124401517297264200007704888203334718804005432323136 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 7) = (4 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 7).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G007V0

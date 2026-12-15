import Submission.Flag7Groups
import Submission.Flag7Checks.G073V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 74, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G074V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 74) 0 = -10404249259605963334959145301482386359008060940274682063535928339160811385600 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 74) = (-4 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 74).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G074V0

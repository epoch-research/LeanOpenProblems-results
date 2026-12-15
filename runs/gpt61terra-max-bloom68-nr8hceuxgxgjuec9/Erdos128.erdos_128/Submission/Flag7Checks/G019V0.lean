import Submission.Flag7Groups
import Submission.Flag7Checks.G018V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 19, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G019V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 19) 0 = 1695799533555614359170663282158644244928473686932442267558400308621947255168 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 19) = (2 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 19).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G019V0

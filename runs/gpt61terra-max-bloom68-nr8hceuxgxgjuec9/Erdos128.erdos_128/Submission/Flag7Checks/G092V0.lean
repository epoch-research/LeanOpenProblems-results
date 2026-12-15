import Submission.Flag7Groups
import Submission.Flag7Checks.G091V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 92, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G092V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 92) 0 = -10580558979745610258531812011660143266577899415210737941492790779775537208832 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 92) = (2 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 92).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G092V0

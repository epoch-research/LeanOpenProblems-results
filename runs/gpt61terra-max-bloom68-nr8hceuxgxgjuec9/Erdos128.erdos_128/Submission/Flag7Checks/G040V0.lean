import Submission.Flag7Groups
import Submission.Flag7Checks.G039V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 40, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G040V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 40) 0 = 7081248081940201604658126242024118236071206383311705286424279828059241877248 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 40) = (1 : ℚ) / 35 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 40).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G040V0

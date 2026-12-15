import Submission.Flag7Groups
import Submission.Flag7Checks.G086V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 87, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G087V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 87) 0 = 6592473359660402304583070840291027100607614330644227705526186936848406201216 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 87) = (11 : ℚ) / 280 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 87).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G087V0

import Submission.Flag7Groups
import Submission.Flag7Checks.G061V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 62, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G062V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 62) 0 = 4726176216799951305799222025283142724224803990910514836113616898604218134080 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 62) = (1 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 62).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G062V0

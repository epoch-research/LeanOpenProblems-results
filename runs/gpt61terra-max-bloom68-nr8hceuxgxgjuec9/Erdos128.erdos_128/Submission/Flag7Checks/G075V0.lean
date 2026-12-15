import Submission.Flag7Groups
import Submission.Flag7Checks.G074V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 75, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G075V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 75) 0 = 5691259792922177171278159192749721370779440874957518462371447481680379245952 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 75) = (59 : ℚ) / 1400 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 75).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G075V0

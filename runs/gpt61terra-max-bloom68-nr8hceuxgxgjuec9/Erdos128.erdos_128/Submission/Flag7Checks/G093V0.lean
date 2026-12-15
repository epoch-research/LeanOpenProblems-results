import Submission.Flag7Groups
import Submission.Flag7Checks.G092V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 93, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G093V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 93) 0 = -5247052202172150787969848659099622183630609764584284328947918403635064287744 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 93) = (39 : ℚ) / 2800 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 93).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G093V0

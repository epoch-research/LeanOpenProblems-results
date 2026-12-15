import Submission.Flag7Groups
import Submission.Flag7Checks.G066V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 67, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G067V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 67) 0 = -3598513278092881202252234782895284170464819387122437902307719117990410567680 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 67) = (-3 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 67).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G067V0

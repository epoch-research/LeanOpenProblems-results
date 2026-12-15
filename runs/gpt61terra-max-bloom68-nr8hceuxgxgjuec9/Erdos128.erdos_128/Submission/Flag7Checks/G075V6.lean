import Submission.Flag7Groups
import Submission.Flag7Checks.G075V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 75, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G075V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 75) 6 = -3811854888077173780902344508070318010724033773102850977283797553804464065152 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G075V6

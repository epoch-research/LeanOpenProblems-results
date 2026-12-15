import Submission.Flag7Groups
import Submission.Flag7Checks.G017V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 18, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G018V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 18) 1 = -4844639359416227790518049481534784121308908666349044042439324832536261131744 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G018V1

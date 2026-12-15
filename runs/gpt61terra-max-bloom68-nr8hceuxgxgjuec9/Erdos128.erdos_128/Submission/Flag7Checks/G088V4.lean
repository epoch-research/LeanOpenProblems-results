import Submission.Flag7Groups
import Submission.Flag7Checks.G087V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 88, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G088V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 88) 4 = 13401811592836455554194560196644971657863494607431400610603025314303390710272 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G088V4

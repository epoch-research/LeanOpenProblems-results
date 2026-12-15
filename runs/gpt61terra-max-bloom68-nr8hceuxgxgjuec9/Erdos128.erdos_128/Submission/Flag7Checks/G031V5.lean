import Submission.Flag7Groups
import Submission.Flag7Checks.G030V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 31, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G031V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 31) 5 = -11703818000390186803494055900030183101766271763971419434005896438881583104 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G031V5

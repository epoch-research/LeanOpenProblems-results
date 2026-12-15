import Submission.Flag7Groups
import Submission.Flag7Checks.G030V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 30, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G030V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 30) 6 = 10420992134148115014339365814092628558211437009624026895567106643042198430336 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G030V6

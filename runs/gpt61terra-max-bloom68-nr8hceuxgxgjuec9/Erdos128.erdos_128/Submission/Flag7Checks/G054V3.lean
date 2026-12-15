import Submission.Flag7Groups
import Submission.Flag7Checks.G053V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 54, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G054V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 54) 3 = -4450235330092078258068569955852113879977224162125022967093443014858992555104 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G054V3

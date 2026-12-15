import Submission.Flag7Groups
import Submission.Flag7Checks.G051V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 51, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G051V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 51) 5 = -21723435853613041148216787929058609909526986548579314104318493462533528650496 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G051V5

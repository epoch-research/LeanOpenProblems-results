import Submission.Flag7Groups
import Submission.Flag7Checks.G086V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 86, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G086V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 86) 6 = -9686392770203727324409787403268028278366906845958131346845934046654578958208 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G086V6

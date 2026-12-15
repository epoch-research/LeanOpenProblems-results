import Submission.Flag7Groups
import Submission.Flag7Checks.G085V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 86, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G086V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 86) 4 = -10508715805551743276002740898351550457319331832012361895092309002495534753600 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G086V4

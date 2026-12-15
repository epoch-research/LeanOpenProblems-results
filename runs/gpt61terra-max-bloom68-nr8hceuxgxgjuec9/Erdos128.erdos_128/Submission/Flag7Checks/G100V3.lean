import Submission.Flag7Groups
import Submission.Flag7Checks.G099V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 100, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G100V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 100) 3 = 5538370543377545975909040938596290468316526241741921183211374053400098125248 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G100V3

import Submission.Flag7Groups
import Submission.Flag7Checks.G054V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 55, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G055V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 55) 3 = -5394016354369681849562487987840192069776107928798566521377969686027712668512 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G055V3

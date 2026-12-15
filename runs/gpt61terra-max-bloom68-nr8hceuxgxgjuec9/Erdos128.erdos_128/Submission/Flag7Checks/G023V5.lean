import Submission.Flag7Groups
import Submission.Flag7Checks.G022V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 23, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G023V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 23) 5 = 6528317093368160201957523453504775967679614092250666920332475167628428630144 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G023V5

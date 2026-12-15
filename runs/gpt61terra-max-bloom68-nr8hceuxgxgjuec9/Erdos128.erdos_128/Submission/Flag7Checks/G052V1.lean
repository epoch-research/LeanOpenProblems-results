import Submission.Flag7Groups
import Submission.Flag7Checks.G051V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 52, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G052V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 52) 1 = -8923708762907859735552878122343544097091418235063333903224641079638694771504 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G052V1

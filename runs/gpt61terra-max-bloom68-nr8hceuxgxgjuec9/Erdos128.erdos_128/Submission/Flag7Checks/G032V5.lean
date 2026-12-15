import Submission.Flag7Groups
import Submission.Flag7Checks.G031V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 32, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G032V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 32) 5 = -2644613898407515551092550069324463567200270893425246224820501618427873624064 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G032V5

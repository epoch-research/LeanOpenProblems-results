import Submission.Flag7Groups
import Submission.Flag7Checks.G010V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 11, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G011V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 11) 1 = 456660215407472346318483729017561724242981770394174467377515436540761367936 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G011V1

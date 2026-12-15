import Submission.Flag7Groups
import Submission.Flag7Checks.G015V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 16, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G016V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 16) 2 = 4492805703959275553322726883998969143710401473794364064932484889673958539008 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G016V2

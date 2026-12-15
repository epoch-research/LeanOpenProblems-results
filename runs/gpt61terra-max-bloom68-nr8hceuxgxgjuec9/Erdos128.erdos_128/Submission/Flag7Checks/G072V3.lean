import Submission.Flag7Groups
import Submission.Flag7Checks.G071V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 72, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G072V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 72) 3 = 3335112554030471009981264030691439230601867075122015822672268490033465255424 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G072V3

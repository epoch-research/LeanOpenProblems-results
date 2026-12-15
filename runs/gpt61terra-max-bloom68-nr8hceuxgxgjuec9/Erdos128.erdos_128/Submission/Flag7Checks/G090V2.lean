import Submission.Flag7Groups
import Submission.Flag7Checks.G089V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 90, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G090V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 90) 2 = -2924401989747582539600478537648858269730256921443357038642493184857117969792 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G090V2

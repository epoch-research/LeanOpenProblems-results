import Submission.Flag7Groups
import Submission.Flag7Checks.G089V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 90, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G090V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 90) 3 = -993519288905071921665258431197378206628980251728999514461821047267407095168 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G090V3

import Submission.Flag7Groups
import Submission.Flag7Checks.G077V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 78, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G078V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 78) 4 = -5800614700489446451014594498149164797482315834707253860167538146495040935936 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G078V4

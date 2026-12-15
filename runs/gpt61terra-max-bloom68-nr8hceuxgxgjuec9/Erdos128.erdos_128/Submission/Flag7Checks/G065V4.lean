import Submission.Flag7Groups
import Submission.Flag7Checks.G065V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 65, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G065V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 65) 4 = 4036848045124979582883295090577747519427406192684907296604570735849873035584 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G065V4

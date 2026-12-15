import Submission.Flag7Groups
import Submission.Flag7Checks.G064V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 65, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G065V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 65) 2 = -2886652350971890080184607825358333573794591504695766157901140015557386524672 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G065V2

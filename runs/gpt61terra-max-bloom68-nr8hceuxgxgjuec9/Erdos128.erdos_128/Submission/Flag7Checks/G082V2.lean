import Submission.Flag7Groups
import Submission.Flag7Checks.G081V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 82, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G082V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 82) 2 = -7948692884497304787962469951456062844654169395047556943272391927171966392384 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G082V2

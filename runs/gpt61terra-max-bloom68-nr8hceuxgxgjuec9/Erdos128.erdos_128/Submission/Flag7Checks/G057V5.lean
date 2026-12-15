import Submission.Flag7Groups
import Submission.Flag7Checks.G057V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 57, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G057V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 57) 5 = -2281320273415542353561403739986602111524739482821132951831945660082575015552 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G057V5

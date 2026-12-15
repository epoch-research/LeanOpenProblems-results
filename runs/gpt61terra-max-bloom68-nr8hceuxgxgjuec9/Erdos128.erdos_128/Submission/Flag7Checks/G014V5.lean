import Submission.Flag7Groups
import Submission.Flag7Checks.G013V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 14, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G014V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 14) 5 = 11043659934390865642419084748877124228159878465630456311199451190321300112640 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G014V5

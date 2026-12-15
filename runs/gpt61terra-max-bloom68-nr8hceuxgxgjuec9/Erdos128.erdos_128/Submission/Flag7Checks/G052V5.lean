import Submission.Flag7Groups
import Submission.Flag7Checks.G052V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 52, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G052V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 52) 5 = -9788338186964635437129513504097857123906195433609641053269255533792963934464 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G052V5

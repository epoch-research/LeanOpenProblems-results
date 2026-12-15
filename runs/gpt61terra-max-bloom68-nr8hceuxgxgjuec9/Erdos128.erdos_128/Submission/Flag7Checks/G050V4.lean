import Submission.Flag7Groups
import Submission.Flag7Checks.G050V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 50, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G050V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 50) 4 = 6953201207067544535783238395836339809372425545115201788590840618259879867392 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G050V4

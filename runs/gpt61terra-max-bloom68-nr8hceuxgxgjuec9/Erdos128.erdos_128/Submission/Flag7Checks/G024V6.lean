import Submission.Flag7Groups
import Submission.Flag7Checks.G024V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 24, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G024V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 24) 6 = -17925531206548509123441644989322446911934007568747930714314093872155027836160 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G024V6

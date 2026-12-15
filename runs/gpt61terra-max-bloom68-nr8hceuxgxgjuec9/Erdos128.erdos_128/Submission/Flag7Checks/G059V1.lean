import Submission.Flag7Groups
import Submission.Flag7Checks.G058V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 59, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G059V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 59) 1 = 706802521322639210275282327060355290382897845142458563706326310459516193968 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G059V1

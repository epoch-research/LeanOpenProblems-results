import Submission.Flag7Groups
import Submission.Flag7Checks.G018V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 19, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G019V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 19) 4 = 5031139491448712740627773334540214951468005048483649204038321514962841709312 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G019V4

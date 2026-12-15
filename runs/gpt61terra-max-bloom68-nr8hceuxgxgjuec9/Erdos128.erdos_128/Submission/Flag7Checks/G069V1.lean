import Submission.Flag7Groups
import Submission.Flag7Checks.G068V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 69, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G069V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 69) 1 = -20959347384398472799254066840206290814902254873808112757893242969700558356848 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G069V1

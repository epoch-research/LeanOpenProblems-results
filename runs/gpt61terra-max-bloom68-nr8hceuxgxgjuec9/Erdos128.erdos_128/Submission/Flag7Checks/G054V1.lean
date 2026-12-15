import Submission.Flag7Groups
import Submission.Flag7Checks.G053V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 54, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G054V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 54) 1 = 3060646630448093132249442581485794732907883536393497063808440482893385957040 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G054V1

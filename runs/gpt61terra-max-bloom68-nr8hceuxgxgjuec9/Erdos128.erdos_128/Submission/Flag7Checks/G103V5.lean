import Submission.Flag7Groups
import Submission.Flag7Checks.G103V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 103, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G103V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 103) 5 = -12257554790146475018935303356460002077428671699888220171274366462661063363392 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G103V5

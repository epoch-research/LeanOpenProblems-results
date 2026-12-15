import Submission.Flag7Groups
import Submission.Flag7Checks.G021V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 21, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G021V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 21) 6 = -3524640023974184556860262101731741393197278148104295394681673666550309679104 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G021V6

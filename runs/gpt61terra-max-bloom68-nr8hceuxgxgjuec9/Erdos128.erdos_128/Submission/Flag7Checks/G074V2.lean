import Submission.Flag7Groups
import Submission.Flag7Checks.G073V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 74, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G074V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 74) 2 = -10702944735458814598480833448087756215667168712745198720697050883390103079936 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G074V2

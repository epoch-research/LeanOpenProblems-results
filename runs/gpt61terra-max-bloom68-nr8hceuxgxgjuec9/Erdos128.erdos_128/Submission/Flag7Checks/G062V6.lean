import Submission.Flag7Groups
import Submission.Flag7Checks.G062V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 62, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G062V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 62) 6 = -16124669410878394728417246999748015332303490718561349466253305153094672151552 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G062V6

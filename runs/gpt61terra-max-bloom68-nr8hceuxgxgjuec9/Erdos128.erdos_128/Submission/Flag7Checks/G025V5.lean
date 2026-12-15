import Submission.Flag7Groups
import Submission.Flag7Checks.G024V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 25, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G025V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 25) 5 = 5654763369447748399870954479747447298534659735933884104954490978459889445632 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G025V5

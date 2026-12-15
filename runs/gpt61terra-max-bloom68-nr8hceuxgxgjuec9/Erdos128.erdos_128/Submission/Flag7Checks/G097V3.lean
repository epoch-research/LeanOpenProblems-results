import Submission.Flag7Groups
import Submission.Flag7Checks.G097V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 97, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G097V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 97) 3 = 9838324949512314623718373665410440376302759935990752151829639322497632597696 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G097V3

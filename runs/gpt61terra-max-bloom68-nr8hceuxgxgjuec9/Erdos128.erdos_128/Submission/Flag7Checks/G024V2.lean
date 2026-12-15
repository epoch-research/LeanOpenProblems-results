import Submission.Flag7Groups
import Submission.Flag7Checks.G023V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 24, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G024V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 24) 2 = 3720237330334643624555746352617368470862175064163962942448589919620209778048 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G024V2

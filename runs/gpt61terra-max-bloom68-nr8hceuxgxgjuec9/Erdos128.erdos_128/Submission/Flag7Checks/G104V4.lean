import Submission.Flag7Groups
import Submission.Flag7Checks.G103V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 104, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G104V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 104) 4 = -4838121806510295221910983037413684781662784453470668763920648474197073002624 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G104V4

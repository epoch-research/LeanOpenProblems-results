import Submission.Flag7Groups
import Submission.Flag7Checks.G075V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 75, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G075V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 75) 4 = 3115059476747137676761011603470322291468817621255594793509231905538348990464 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G075V4

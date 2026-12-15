import Submission.Flag7Groups
import Submission.Flag7Checks.G090V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 91, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G091V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 91) 6 = 31775687116527590797148237416813807417904557591914412684315813195499861480832 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G091V6

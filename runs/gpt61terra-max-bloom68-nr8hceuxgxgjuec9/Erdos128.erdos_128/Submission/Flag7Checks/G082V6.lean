import Submission.Flag7Groups
import Submission.Flag7Checks.G082V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 82, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G082V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 82) 6 = -4247996263825522833367575758451417795109806917076424208974838080959270994560 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G082V6

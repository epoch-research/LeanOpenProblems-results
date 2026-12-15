import Submission.Flag7Groups
import Submission.Flag7Checks.G047V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 47, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G047V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 47) 6 = -1981987757499455919053540703129989601445414354795704357483551229724133732352 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G047V6

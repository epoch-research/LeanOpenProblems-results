import Submission.Flag7Groups
import Submission.Flag7Checks.G011V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 12, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G012V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 12) 4 = 2962497280237129611909593661625616447230538065345408998998429341111416867168 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G012V4

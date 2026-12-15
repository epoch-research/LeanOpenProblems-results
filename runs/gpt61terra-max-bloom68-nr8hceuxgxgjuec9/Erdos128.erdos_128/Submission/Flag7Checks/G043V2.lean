import Submission.Flag7Groups
import Submission.Flag7Checks.G042V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 43, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G043V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 43) 2 = -3745117437930919992835047045747957564431189718824576728298772755755164119648 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G043V2

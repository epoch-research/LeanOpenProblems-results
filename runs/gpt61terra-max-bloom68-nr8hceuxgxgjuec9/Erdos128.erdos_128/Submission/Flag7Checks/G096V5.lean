import Submission.Flag7Groups
import Submission.Flag7Checks.G095V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 96, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G096V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 96) 5 = 15771480885052178421123897154563972816956247393526564713165536448116393358336 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G096V5

import Submission.Flag7Groups
import Submission.Flag7Checks.G088V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 88, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G088V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 88) 5 = -9536305930133735723988667741303424894230811391089504338261939967993011697664 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G088V5

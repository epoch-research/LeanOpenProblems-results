import Submission.Flag7Groups
import Submission.Flag7Checks.G095V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 95, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G095V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 95) 6 = 16370693665629424256071547486259405539819514032538421094736172494770643796608 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G095V6

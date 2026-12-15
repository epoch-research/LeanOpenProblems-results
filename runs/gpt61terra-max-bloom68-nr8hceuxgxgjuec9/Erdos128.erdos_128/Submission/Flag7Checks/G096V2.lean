import Submission.Flag7Groups
import Submission.Flag7Checks.G095V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 96, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G096V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 96) 2 = -33501804336117172660256990547232240569677292757849552063156039046070736207872 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G096V2

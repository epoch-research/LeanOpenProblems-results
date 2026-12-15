import Submission.Flag7Groups
import Submission.Flag7Checks.G043V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 44, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G044V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 44) 2 = 7895864113334441880410409219880923685270639626267802717772042232643549880800 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G044V2

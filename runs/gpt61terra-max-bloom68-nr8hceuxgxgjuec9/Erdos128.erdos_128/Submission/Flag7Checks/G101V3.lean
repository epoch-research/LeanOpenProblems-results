import Submission.Flag7Groups
import Submission.Flag7Checks.G101V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 101, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G101V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 101) 3 = 14652285030367289693359640860692528723978029754805205683330752693592829067264 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G101V3

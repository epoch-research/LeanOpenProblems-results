import Submission.Flag7Groups
import Submission.Flag7Checks.G044V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 44, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G044V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 44) 6 = -6215204590070820851129805646309489607534454414972492182982143374193475126528 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G044V6

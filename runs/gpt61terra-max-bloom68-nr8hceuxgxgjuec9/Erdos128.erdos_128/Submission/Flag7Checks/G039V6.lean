import Submission.Flag7Groups
import Submission.Flag7Checks.G038V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 39, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G039V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 39) 6 = -6655767919548760586950604203129082148077336687351456623540588467140629757952 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G039V6

import Submission.Flag7Groups
import Submission.Flag7Checks.G038V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 39, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G039V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 39) 2 = 26076049019454417528762755756659541758928440788860277786320475569617408585728 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G039V2

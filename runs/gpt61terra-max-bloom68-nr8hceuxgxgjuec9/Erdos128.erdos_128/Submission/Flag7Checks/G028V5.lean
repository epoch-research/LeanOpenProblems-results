import Submission.Flag7Groups
import Submission.Flag7Checks.G027V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 28, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G028V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 28) 5 = 7045948657234771371215487463796387832456876387602274460680636926992191043584 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G028V5

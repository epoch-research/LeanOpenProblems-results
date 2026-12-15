import Submission.Flag7Groups
import Submission.Flag7Checks.G050V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 51, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G051V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 51) 3 = -2092912801493005662684363949282576411696954973145978070690934684810203924320 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G051V3

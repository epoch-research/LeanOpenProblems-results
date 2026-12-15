import Submission.Flag7Groups
import Submission.Flag7Checks.G021V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 21, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G021V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 21) 5 = 703164134489746111094452801226808420392617431414603834252049375721601676416 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G021V5

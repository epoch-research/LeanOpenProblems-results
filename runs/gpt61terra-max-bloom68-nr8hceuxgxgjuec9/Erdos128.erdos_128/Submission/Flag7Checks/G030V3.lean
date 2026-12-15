import Submission.Flag7Groups
import Submission.Flag7Checks.G029V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 30, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G030V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 30) 3 = -7505546673061846406815843835648169881142998621665941997814286297864206763456 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G030V3

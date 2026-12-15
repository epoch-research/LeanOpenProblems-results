import Submission.Flag7Groups
import Submission.Flag7Checks.G091V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 92, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G092V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 92) 2 = -9500865886397891460934330808698017794410759562686336922585465445900534628992 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G092V2

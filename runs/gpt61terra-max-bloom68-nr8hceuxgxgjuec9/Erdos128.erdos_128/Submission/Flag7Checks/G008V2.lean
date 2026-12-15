import Submission.Flag7Groups
import Submission.Flag7Checks.G007V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 8, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G008V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 8) 2 = 1834293567046484065191233256093390030552557723003688699495153763814196568640 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G008V2

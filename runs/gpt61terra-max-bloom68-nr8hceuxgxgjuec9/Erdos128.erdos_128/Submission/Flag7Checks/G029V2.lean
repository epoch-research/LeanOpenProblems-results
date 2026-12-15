import Submission.Flag7Groups
import Submission.Flag7Checks.G028V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 29, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G029V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 29) 2 = 5852796755271752513619165322082288937858493611528926240195893190976987934144 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G029V2

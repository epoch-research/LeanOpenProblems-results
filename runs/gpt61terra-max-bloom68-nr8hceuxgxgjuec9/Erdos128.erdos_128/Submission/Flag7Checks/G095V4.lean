import Submission.Flag7Groups
import Submission.Flag7Checks.G095V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 95, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G095V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 95) 4 = 14833033368258223745363079173102896477868190450418459277348991591629610699264 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G095V4

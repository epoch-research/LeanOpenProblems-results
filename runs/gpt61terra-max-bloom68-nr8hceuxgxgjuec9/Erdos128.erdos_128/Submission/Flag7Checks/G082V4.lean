import Submission.Flag7Groups
import Submission.Flag7Checks.G082V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 82, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G082V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 82) 4 = -3880457524406004885979399897196735702984244148134162244962464629107469636608 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G082V4

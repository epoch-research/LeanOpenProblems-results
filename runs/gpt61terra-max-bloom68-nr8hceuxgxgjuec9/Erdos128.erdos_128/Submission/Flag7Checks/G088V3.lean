import Submission.Flag7Groups
import Submission.Flag7Checks.G087V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 88, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G088V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 88) 3 = -3872896144370580176367112665606602337110726422453202813268594415564139489664 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G088V3

import Submission.Flag7Groups
import Submission.Flag7Checks.G105V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 106, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G106V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 106) 6 = 22379821435154662595686822322381949782983941934047629877312832228458387013632 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G106V6

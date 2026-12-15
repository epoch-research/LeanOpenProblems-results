import Submission.Flag7Groups
import Submission.Flag7Checks.G044V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 44, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G044V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 44) 4 = -6429951956276193188262659768739618114660415871345467694566767791758848037280 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G044V4

import Submission.Flag7Groups
import Submission.Flag7Checks.G100V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 100, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G100V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 100) 6 = -1486247066761445359378990499485775051106080355304455605497272864847110270720 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G100V6

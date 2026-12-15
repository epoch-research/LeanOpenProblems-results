import Submission.Flag7Groups
import Submission.Flag7Checks.G093V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 93, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G093V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 93) 4 = 14065491421175586130885425232902863724102647955187118450698050808350575116992 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G093V4

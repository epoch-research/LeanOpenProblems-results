import Submission.Flag7Groups
import Submission.Flag7Checks.G002V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 3, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G003V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 3) 6 = 7738661448504954995536035470929443998063339179980085249324229699433952106496 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G003V6

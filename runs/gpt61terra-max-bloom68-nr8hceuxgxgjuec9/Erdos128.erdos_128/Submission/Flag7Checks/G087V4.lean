import Submission.Flag7Groups
import Submission.Flag7Checks.G086V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 87, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G087V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 87) 4 = 9964388164259897534939901970240729685806299056333735165332691965161856023552 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G087V4

import Submission.Flag7Groups
import Submission.Flag7Checks.G034V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 35, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G035V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 35) 4 = 142615915247053236803666844778793698803566015546135066940611620190544712832 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G035V4

import Submission.Flag7Groups
import Submission.Flag7Checks.G043V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 43, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G043V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 43) 4 = 9211928946008204932906985681049155349299901866291056157063556178202869631200 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G043V4

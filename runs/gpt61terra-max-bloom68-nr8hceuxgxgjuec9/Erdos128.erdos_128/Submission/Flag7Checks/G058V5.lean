import Submission.Flag7Groups
import Submission.Flag7Checks.G058V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 58, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G058V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 58) 5 = -7368222301081548161819169611173421054350332467976416714554569558186207611520 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G058V5

import Submission.Flag7Groups
import Submission.Flag7Checks.G082V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 82, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G082V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 82) 5 = -3138400192876301483929365620378097893040290559749896987468816966950181051008 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G082V5

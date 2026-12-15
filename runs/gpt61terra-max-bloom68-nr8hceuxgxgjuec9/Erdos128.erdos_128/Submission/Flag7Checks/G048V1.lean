import Submission.Flag7Groups
import Submission.Flag7Checks.G047V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 48, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G048V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 48) 1 = -5532164444856644206334620263563900461085009964592915704843318641317738639920 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G048V1

import Submission.Flag7Groups
import Submission.Flag7Checks.G047V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 48, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G048V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 48) 2 = 6083446395189336009985004729324687835284469656564075306345156543796631336368 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G048V2

import Submission.Flag7Groups
import Submission.Flag7Checks.G070V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 70, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G070V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 70) 4 = 362423988075770094696948200603587145878764132985190315718303013192368710976 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G070V4

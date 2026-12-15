import Submission.Flag7Groups
import Submission.Flag7Checks.G048V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 49, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G049V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 49) 1 = -3090471729005941782576529817614299328389645439856381050465074875229780091392 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G049V1

import Submission.Flag7Groups
import Submission.Flag7Checks.G068V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 69, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G069V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 69) 3 = 13158900722304300214370994601051570048462684729607588009519688274101309660672 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G069V3

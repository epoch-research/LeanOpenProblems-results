import Submission.Flag7Groups
import Submission.Flag7Checks.G069V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 70, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G070V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 70) 3 = 9025815210752484491889380145050764909900554792214902869172879705028963523328 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G070V3

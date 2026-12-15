import Submission.Flag7Groups
import Submission.Flag7Checks.G041V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 41, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G041V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 41) 6 = -12460298748186622092144792158157526675212667899217663012578965988258668356608 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G041V6

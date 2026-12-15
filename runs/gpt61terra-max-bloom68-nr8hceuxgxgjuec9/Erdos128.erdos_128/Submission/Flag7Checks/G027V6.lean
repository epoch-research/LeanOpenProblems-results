import Submission.Flag7Groups
import Submission.Flag7Checks.G027V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 27, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G027V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 27) 6 = 840524811283393221146158222814918432164047279872324426647167295960597390464 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G027V6

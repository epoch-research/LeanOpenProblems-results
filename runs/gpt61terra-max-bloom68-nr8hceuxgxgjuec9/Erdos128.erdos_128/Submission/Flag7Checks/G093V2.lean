import Submission.Flag7Groups
import Submission.Flag7Checks.G092V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 93, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G093V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 93) 2 = -3116221869876031716884640322595857976813485147791841203643800928062659324544 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G093V2

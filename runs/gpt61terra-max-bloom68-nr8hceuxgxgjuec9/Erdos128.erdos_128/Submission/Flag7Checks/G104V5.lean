import Submission.Flag7Groups
import Submission.Flag7Checks.G104V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 104, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G104V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 104) 5 = 8611556813044036126249096839226473785360619044222587557228211192058978631744 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G104V5

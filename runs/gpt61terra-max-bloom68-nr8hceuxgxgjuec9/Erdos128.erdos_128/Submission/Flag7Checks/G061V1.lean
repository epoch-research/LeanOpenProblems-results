import Submission.Flag7Groups
import Submission.Flag7Checks.G060V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 61, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G061V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 61) 1 = 1981485589701496668177648886617210985805395351268813421475660436512677220608 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G061V1

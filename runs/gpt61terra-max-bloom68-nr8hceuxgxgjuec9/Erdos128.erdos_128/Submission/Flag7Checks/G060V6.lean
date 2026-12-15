import Submission.Flag7Groups
import Submission.Flag7Checks.G060V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 60, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G060V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 60) 6 = -1317809923451823281480229727054145882276850419888612156080834923759091154688 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G060V6

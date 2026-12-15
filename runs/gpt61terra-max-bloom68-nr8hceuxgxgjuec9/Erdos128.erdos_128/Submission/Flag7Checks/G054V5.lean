import Submission.Flag7Groups
import Submission.Flag7Checks.G054V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 54, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G054V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 54) 5 = -2366942866404819004417297085461392614288220059299822266286413325910270152704 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G054V5

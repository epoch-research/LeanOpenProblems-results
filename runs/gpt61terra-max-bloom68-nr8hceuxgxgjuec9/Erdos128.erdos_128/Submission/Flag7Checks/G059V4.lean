import Submission.Flag7Groups
import Submission.Flag7Checks.G059V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 59, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G059V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 59) 4 = -8412210064257209051723345425723492668853382296442039086887972545013062321472 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G059V4

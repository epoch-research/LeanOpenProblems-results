import Submission.Flag7Groups
import Submission.Flag7Checks.G046V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 46, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G046V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 46) 6 = 12774635050250932105405299494509518814251543531043873927749777066467973381888 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G046V6

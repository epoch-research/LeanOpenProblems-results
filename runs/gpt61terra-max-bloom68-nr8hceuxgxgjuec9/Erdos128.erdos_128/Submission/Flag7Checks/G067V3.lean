import Submission.Flag7Groups
import Submission.Flag7Checks.G066V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 67, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G067V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 67) 3 = 15727541121459164298046607743237548924505648683822821317692458134502463406080 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G067V3

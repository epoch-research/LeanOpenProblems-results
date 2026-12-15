import Submission.Flag7Groups
import Submission.Flag7Checks.G065V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 66, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G066V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 66) 2 = -9555637160300537834761589392518056254560911663681884262131493814923536594176 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G066V2

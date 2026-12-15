import Submission.Flag7Groups
import Submission.Flag7Checks.G006V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 7, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G007V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 7) 2 = -1767996461614096648242016630697953686004147726312381561711244372700576430848 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G007V2

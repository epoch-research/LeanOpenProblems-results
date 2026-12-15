import Submission.Flag7Groups
import Submission.Flag7Checks.G065V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 65, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G065V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 65) 6 = 5226754242835440484977589740439057267290833801122416171914460240172464134784 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G065V6

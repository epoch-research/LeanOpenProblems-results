import Submission.Flag7Groups
import Submission.Flag7Checks.G051V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 52, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G052V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 52) 2 = 4534735266782991212279212642024800951084058502828099809213434933111294129744 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G052V2

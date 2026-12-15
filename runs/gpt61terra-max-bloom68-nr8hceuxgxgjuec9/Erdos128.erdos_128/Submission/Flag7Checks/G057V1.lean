import Submission.Flag7Groups
import Submission.Flag7Checks.G056V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 57, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G057V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 57) 1 = 4354273887609086828958372418249826271982924110470645941821559604774294643072 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G057V1

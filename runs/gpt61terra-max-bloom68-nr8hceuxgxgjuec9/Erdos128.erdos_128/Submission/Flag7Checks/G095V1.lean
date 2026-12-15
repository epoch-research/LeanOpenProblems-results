import Submission.Flag7Groups
import Submission.Flag7Checks.G094V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 95, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G095V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 95) 1 = -9551659269399214373230582330394004546856315002611380835457632016176015932032 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G095V1

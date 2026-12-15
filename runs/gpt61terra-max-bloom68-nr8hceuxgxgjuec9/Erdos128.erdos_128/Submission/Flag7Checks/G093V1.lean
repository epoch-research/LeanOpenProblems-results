import Submission.Flag7Groups
import Submission.Flag7Checks.G092V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 93, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G093V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 93) 1 = 3926589390316773148396150064177325776087067948678507677128028069295154305984 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G093V1

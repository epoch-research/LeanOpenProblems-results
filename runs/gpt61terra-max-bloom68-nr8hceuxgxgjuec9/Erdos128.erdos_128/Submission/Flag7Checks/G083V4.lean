import Submission.Flag7Groups
import Submission.Flag7Checks.G082V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 83, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G083V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 83) 4 = 14355606945993328432349391506842758057456592589201163697176381631496473138176 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G083V4

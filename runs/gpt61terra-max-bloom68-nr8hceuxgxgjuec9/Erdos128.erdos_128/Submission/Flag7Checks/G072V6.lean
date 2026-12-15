import Submission.Flag7Groups
import Submission.Flag7Checks.G072V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 72, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G072V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 72) 6 = 5238682008392859373545977033611984156752206561090424335260018477996643781888 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G072V6

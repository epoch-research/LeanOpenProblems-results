import Submission.Flag7Groups
import Submission.Flag7Checks.G038V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 38, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G038V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 38) 6 = 20442861238483987481554003074461100878005896295246658995355066795829592864896 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G038V6

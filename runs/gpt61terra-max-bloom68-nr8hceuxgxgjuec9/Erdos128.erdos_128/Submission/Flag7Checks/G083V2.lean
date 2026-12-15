import Submission.Flag7Groups
import Submission.Flag7Checks.G082V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 83, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G083V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 83) 2 = -5713419836376432105480170707773357483097924402805401208675139067543612749440 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G083V2

import Submission.Flag7Groups
import Submission.Flag7Checks.G056V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 56, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G056V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 56) 4 = 6501220405348086354409745052048321644425288656052960635100313432118909704064 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G056V4

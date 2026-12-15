import Submission.Flag7Groups
import Submission.Flag7Checks.G056V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 56, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G056V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 56) 6 = 5205564387678286669306507848676632899865318670541422375455873759686414568192 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G056V6

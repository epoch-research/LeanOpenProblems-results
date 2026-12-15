import Submission.Flag7Groups
import Submission.Flag7Checks.G055V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 55, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G055V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 55) 5 = 2086610539404996661175803744882943328796255367598345145675068670159377637248 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G055V5

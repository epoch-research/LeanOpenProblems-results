import Submission.Flag7Groups
import Submission.Flag7Checks.G028V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 29, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G029V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 29) 3 = -7919753441157965783709998773212116855701973958295312301245424677252134901312 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G029V3

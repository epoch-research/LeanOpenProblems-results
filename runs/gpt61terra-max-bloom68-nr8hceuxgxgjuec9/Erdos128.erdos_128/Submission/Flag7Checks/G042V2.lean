import Submission.Flag7Groups
import Submission.Flag7Checks.G041V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 42, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G042V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 42) 2 = 2343125162264889974834151037213552232393060067529177364134616039315983793920 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G042V2

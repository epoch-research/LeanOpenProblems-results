import Submission.Flag7Groups
import Submission.Flag7Checks.G033V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 33, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G033V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 33) 6 = 11321933506237663132334907368006888994831855505380958579247910484038613352448 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G033V6

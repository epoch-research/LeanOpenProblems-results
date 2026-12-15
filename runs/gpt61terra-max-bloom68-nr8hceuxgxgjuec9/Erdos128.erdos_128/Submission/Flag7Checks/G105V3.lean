import Submission.Flag7Groups
import Submission.Flag7Checks.G104V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 105, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G105V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 105) 3 = 2113648504932275348765692405067481987325430451342172837011978302120379039744 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G105V3

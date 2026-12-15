import Submission.Flag7Groups
import Submission.Flag7Checks.G018V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 18, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G018V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 18) 6 = 572342890750901163734326722256260624258849133517926779918061951946856724608 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G018V6

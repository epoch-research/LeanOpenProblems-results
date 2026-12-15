import Submission.Flag7Groups
import Submission.Flag7Checks.G077V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 77, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G077V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 77) 6 = -3444077199144808181295279375579981573773955974800021671093672522034065019776 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G077V6

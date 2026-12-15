import Submission.Flag7Groups
import Submission.Flag7Checks.G001V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 2, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G002V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 2) 6 = 1671157475220957295666835418298127130923599565832349272755081089413755616768 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G002V6

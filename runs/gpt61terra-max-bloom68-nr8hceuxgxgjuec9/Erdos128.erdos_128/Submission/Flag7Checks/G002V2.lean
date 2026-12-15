import Submission.Flag7Groups
import Submission.Flag7Checks.G001V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 2, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G002V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 2) 2 = 2283462097351531572949917185315988536191738541328822799362790257037495071360 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G002V2

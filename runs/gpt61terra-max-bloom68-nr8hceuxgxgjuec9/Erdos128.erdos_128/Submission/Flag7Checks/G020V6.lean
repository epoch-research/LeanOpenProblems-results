import Submission.Flag7Groups
import Submission.Flag7Checks.G020V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 20, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G020V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 20) 6 = 33650225910463071659192161454707920835955936603405677692506079177564911655168 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G020V6

import Submission.Flag7Groups
import Submission.Flag7Checks.G076V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 77, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G077V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 77) 3 = 2001863579874419583857985929046275574083053156443320697050405561918383625856 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G077V3

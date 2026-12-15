import Submission.Flag7Groups
import Submission.Flag7Checks.G105V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 106, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G106V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 106) 3 = 4117523791778372547291527050823181911682733972123598387761825490152746680832 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G106V3

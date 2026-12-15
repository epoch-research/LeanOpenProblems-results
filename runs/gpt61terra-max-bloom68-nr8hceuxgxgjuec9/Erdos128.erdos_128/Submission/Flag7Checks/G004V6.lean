import Submission.Flag7Groups
import Submission.Flag7Checks.G003V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 4, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G004V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 4) 6 = -526731258987850972440252249651108400673461184862302155415168838628406750208 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G004V6

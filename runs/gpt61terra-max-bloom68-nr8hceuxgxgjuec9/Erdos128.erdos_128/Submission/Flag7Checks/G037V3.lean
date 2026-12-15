import Submission.Flag7Groups
import Submission.Flag7Checks.G037V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 37, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G037V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 37) 3 = -395507086060312391812078744224519798001351124789079713453329108588019345728 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G037V3

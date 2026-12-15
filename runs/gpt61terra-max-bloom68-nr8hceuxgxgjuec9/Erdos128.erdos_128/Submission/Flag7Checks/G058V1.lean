import Submission.Flag7Groups
import Submission.Flag7Checks.G057V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 58, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G058V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 58) 1 = -16679911212929327673456120796864393069191361493970197022798914551005110729824 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G058V1

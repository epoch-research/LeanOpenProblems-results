import Submission.Flag7Groups
import Submission.Flag7Checks.G080V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 81, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G081V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 81) 1 = -531706627649073211970112984788627813933049444975390458208111788094229012800 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G081V1

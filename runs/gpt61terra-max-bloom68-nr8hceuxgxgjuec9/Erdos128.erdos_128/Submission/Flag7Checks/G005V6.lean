import Submission.Flag7Groups
import Submission.Flag7Checks.G004V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 5, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G005V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 5) 6 = 13487671856710730064259029726703534967084436683779558215706992768004037345280 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G005V6

import Submission.Flag7Groups
import Submission.Flag7Checks.G026V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 27, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G027V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 27) 0 = 2288177774396868944902911130023986485303673894834547103794632460179122125184 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 27) = (13 : ℚ) / 350 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 27).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G027V0

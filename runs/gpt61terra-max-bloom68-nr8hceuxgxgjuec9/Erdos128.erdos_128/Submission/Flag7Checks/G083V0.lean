import Submission.Flag7Groups
import Submission.Flag7Checks.G082V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 83, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G083V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 83) 0 = 1758243950073723161788532473755689739608707684498366746087965763844629918080 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 83) = (0 : ℚ) / 1 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 83).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G083V0

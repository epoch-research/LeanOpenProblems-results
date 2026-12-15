import Submission.Flag7Groups
import Submission.Flag7Checks.G019V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 20, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G020V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 20) 0 = -14703438478730611196789671962177153363262511213218212675492978868935466268160 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 20) = (2 : ℚ) / 35 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 20).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G020V0

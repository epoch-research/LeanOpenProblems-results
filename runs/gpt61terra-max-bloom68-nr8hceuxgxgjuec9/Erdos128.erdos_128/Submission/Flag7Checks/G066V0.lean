import Submission.Flag7Groups
import Submission.Flag7Checks.G065V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 66, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G066V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 66) 0 = -7751577887060143683698172645654606050768207338940427660301290897892505425536 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 66) = (-4 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 66).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G066V0

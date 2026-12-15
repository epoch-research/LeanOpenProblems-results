import Submission.Flag7Groups
import Submission.Flag7Checks.G014V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 16, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G016V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 16) 0 = 1018372594068698507894903056062955036121842821722678903860645710912537449408 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 16) = (1 : ℚ) / 35 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 16).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G016V0

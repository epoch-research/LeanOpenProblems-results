import Submission.Flag7Groups
import Submission.Flag7Checks.G022V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 23, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G023V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 23) 0 = -2983331931062271691133742193132488623335851061564385909973182123606616833760 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 23) = (0 : ℚ) / 1 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 23).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G023V0

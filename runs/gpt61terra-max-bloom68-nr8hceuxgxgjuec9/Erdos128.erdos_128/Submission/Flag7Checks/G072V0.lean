import Submission.Flag7Groups
import Submission.Flag7Checks.G071V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 72, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G072V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 72) 0 = -4792872391141971243294893418339210323556532893888606680547417309389517307200 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 72) = (47 : ℚ) / 1400 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 72).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G072V0

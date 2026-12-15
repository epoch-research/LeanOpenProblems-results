import Submission.Flag7Groups
import Submission.Flag7Checks.G069V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 70, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G070V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 70) 0 = 760844544348912527260640710505612537427419129501675142906729489978144931104 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 70) = (141 : ℚ) / 2800 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 70).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G070V0

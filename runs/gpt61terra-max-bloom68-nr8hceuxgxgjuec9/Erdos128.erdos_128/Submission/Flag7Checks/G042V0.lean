import Submission.Flag7Groups
import Submission.Flag7Checks.G041V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 42, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G042V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 42) 0 = 4732898011391825760125887011179466148459939152200410214758271466584258802288 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 42) = (87 : ℚ) / 2800 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 42).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G042V0

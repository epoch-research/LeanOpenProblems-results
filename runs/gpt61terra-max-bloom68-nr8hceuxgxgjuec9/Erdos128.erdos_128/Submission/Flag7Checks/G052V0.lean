import Submission.Flag7Groups
import Submission.Flag7Checks.G051V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 52, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G052V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 52) 0 = -13493919542168890526839697674684170151156317511355505492977205936954965878656 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 52) = (-1 : ℚ) / 350 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 52).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G052V0

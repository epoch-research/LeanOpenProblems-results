import Submission.Flag7Groups
import Submission.Flag7Checks.G078V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 79, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G079V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 79) 0 = -8237530997672264270140397537961578764409741695332980341387687996398345724416 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 79) = (-1 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 79).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G079V0

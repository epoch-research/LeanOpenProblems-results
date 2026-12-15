import Submission.Flag7Groups
import Submission.Flag7Checks.G096V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 97, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G097V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 97) 0 = 5088880177727635253603076669677971648309831881964882690072135297008330407616 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 97) = (43 : ℚ) / 1400 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 97).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G097V0

import Submission.Flag7Groups
import Submission.Flag7Checks.G093V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 95, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G095V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 95) 0 = -19080197834504658829894481269008107628455823155942626709760239105841749675904 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 95) = (-41 : ℚ) / 2800 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 95).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G095V0

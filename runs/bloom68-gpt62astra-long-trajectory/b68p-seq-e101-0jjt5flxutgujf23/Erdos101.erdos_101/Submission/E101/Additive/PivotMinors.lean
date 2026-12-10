import Submission.E101.Additive.PivotFactors

/-! Ground reduction checks, separated from the algebraic soundness proof. -/
namespace E101.Terminal.Pivot.Check
open Role
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem validA : Valid (packet A) certA := by constructor <;> decide +kernel
theorem validB : Valid (packet B) certB := by constructor <;> decide +kernel
theorem validC : Valid (packet C) certC := by constructor <;> decide +kernel
theorem validD : Valid (packet D) certD := by constructor <;> decide +kernel

end E101.Terminal.Pivot.Check

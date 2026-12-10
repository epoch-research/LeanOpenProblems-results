import Submission.DesignSupply
import Submission.RunWorld
import Submission.RunBudgets

/-! # Scheduled runs from the finite local design -/

namespace Erdos66.Design

/-- The local design supplies a scheduled run for any extra stage budget. -/
theorem scheduled (extra : ℕ → ℕ) : Nonempty (RunBudgets.Scheduled extra) :=
  RunBudgets.exists_scheduled (DesignSchedule.gapSupply32_of_apSupply apSupply) extra

end Erdos66.Design

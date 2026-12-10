import Submission.GraphLoss
import Submission.NearGraphStats
import Submission.ScheduledSlots

/-! # Loop control for the scheduled near graph -/

namespace Erdos66.ActualLoopInput
open ScheduledSlots Erdos66.Stream

/-- The scheduled loop fraction controls the loops of the actual near graph. -/
theorem control (s : Sliding.Chain SlotCertificate.Good ScheduledSlots.F) :
    NearGraphStats.LoopControl s (mask s) (color s) := by
  refine ⟨s.loopFrac, s.loopFrac_tendsto_of_charge (W := W) (fun k ↦ ?_), ?_⟩
  · simpa [Sliding.Chain.trimCharge, Sliding.Chain.loopCharge, trim, loops] using F_trim k
  · exact (s.eventually_loopFrac (mask s) (color s) (fun i _ ↦ loopable s i)).mono
      (fun J h n hn ↦ h n hn s.stage (NearGraphStats.Near s J))

end Erdos66.ActualLoopInput

import Submission.ActualHalfInputs
import Submission.ActualLoopInput

/-! # Calibrated simple-graph expectation on the constructed physical stream -/

namespace Erdos66.PhysicalGraphStats
open ScheduledSlots Erdos66.Stream ProductBernoulli
noncomputable section
variable (s : Sliding.Chain SlotCertificate.Good ScheduledSlots.F)

theorem eventually_stats (cut : ℕ) (hp : Legal (StreamCal.weight (C s) Arch.arc (prime s) (cut+1))) :
    NearGraphStats.Achieves s (mask s) (color s) (StreamCal.weight (C s) Arch.arc (prime s) (cut+1))
      (fun J => (RankBudget.nearWeight (s.r J) : ℝ)) :=
  NearGraphStats.of_inputs s (mask s) (color s) hp (fun _ => Nat.cast_nonneg _) (pinned s)
    (ActualHalfInputs.halves s cut) (ActualLoopInput.control s)

end
end Erdos66.PhysicalGraphStats

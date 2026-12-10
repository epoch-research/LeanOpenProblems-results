import Submission.NearGraphStats
import Submission.NearWeights

/-! # The two calibrated half-row estimates for the scheduled physical slots -/

namespace Erdos66.ActualHalfInputs
open Erdos66.Stream ScheduledSlots

/-- The ordinary and exponentially weighted collision-marked half-row estimates,
uniform over the target cell with the physical cutoff `cut+1`. -/
theorem halves (s : Sliding.Chain SlotCertificate.Good ScheduledSlots.F) (cut : ℕ) :
    NearGraphStats.Halves s (mask s) (color s) (StreamCal.weight (C s) Arch.arc (prime s) (cut+1))
      (fun J => (RankBudget.nearWeight (s.r J) : ℝ)) :=
  ⟨NearWeights.α s, NearWeights.β s, NearWeights.α_tendsto s, NearWeights.β_tendsto s,
    NearWeights.stage s (cut+1)⟩

end Erdos66.ActualHalfInputs

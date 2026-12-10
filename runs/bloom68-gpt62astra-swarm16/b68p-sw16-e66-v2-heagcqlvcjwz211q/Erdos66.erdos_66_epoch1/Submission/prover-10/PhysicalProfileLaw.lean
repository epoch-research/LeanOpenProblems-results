import Submission.ScheduledSlots
import Submission.ProfileEntropy

/-! # Profile entropy inputs for the physical stream

`mask s i` and `color s i` are chain-indexed. Their physical slot in `C s` is
`i+1`; slot zero is the empty mask handled by the generic configuration laws.
-/

namespace Erdos66.PhysicalProfileLaw
open Erdos66.Sliding Erdos66.Stream Erdos66.ScheduledSlots

variable {D : ℕ → ℝ} (s : Chain SlotCertificate.Good D)

set_option linter.defProp false in
/-- The chosen law for the physical profile codes, including at the dummy slot. -/
def law : Profiles.Law (C s) :=
  ProfileEntropy.config_law s (mask s) (color s) (fun i => (dataAt s i).bounded)

/-- Carry-zero row cardinalities are bounded by the physical radix cost. -/
theorem cyclicBound : Profiles.CyclicBound (C s) (radixCost s) :=
  ProfileEntropy.config_cyclicBound s (mask s) (color s) (G := radixCost s)
    (fun i => (dataAt s i).pair_le)

/-- The descriptor capacity is exactly the one in the slot certificate. -/
theorem profiles_eq_slotCost : profiles s = Profiles.slotCost (C s) (radixCost s) := rfl

/-- The prime log bound applies at `i+1`, not at the dummy physical slot. -/
theorem smallSlots : ScheduleEntropy.SmallSlots s (profiles s) RankBudget.eps :=
  ProfileEntropy.smallSlots_of_profile_log s (mask s) (color s) (G := radixCost s)
    (p := fun i => prime s (i+1)) (fun k => (RankBudget.eps_pos k).le)
    (fun i => (dataAt s i).p_le) (profile_log s)

end Erdos66.PhysicalProfileLaw

import Submission.ScheduledNet
import Submission.PhysicalProfileLaw

/-! # Uniform realized net for the actual slot construction -/

namespace Erdos66.PhysicalNet
open Erdos66.Sliding Erdos66.ScheduledSlots Erdos66.Stream.Profiles Filter Topology
variable {D : ℕ → ℝ} (s : Chain SlotCertificate.Good D)

/-- Graphs and their multiplicities factor through one small realized net,
at every horizon, beyond a threshold independent of the finite horizon. -/
theorem eventually_slice : ∀ᶠ J : ℕ in atTop, ∀ N,
    ScheduledNet.GraphCode s (mask s) (color s) (PhysicalProfileLaw.law s) J N ∧
    ((realizedCodes (PhysicalProfileLaw.law s) (ScheduledNet.TStage s J) (s.targetSlice J N)).card : ℝ) ≤
      ScheduleEntropy.budget s RankBudget.eps J :=
  ScheduledNet.eventually_slice s (mask s) (color s) (PhysicalProfileLaw.law s)
    (PhysicalProfileLaw.cyclicBound s) (fun k ↦ (RankBudget.eps_pos k).le) (PhysicalProfileLaw.smallSlots s)

/-- Log-entropy hypothesis of `Certificate.realize` at the physical budget. -/
theorem entropy_limit : Tendsto (fun J : ℕ ↦
    (Real.log (3 * ScheduleEntropy.budget s RankBudget.eps J + 1) + J + 1) / (s.L J / 4)) atTop (𝓝 0) :=
  ScheduledNet.entropy_limit s (fun k ↦ (RankBudget.eps_pos k).le) eps_tendsto

end Erdos66.PhysicalNet

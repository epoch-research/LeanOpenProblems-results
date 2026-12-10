import Submission.Production
import Submission.FundedActivity
import Submission.ChosenScaleLimits11
import Submission.ChosenCutBudget29
import Submission.NearCoarse4

/-! # Coarse near-stage control for the production chart -/

namespace Erdos66.Roll.Production

/-- At the production reserve, the degree and activity exponents leave a gap of `256 - 27`
that absorbs every fixed tilt at the physical row-width scale. -/
noncomputable def nearCoarse3 (a : System) :
    NearStage.Coarse (a.chart reserve) (Activity.unitProb (a.chart reserve) Kernel.model)
      (NearRows.V (a.chart reserve)) (NearRows.matrix (a.chart reserve))
      (fun k => (2 : ℝ) ^ (WindowProduct.maxWidth (a.level k) + 1)) (NearGate.Ctx (a.chart reserve)) := by
  refine NearCoarse.of_counts4096 (a.chart reserve) _ (fun j => (a.tile j).keyPalette) _ a.w
    ((a.chart reserve).covers_keyPalette a.tile (fun _ => rfl))
    (a.scalarScales reserve (root_paid a.K)).limits.2.1
    (a.coarse_counts4096_29 WindowProduct.mono_maxWidth width_ok) ?_ ?_
  · have hcoef (x : ℝ) : -((4096 : ℕ) : ℝ) * x / 16 = -256 * x := by push_cast; ring
    simpa only [Activity.coe_unitProb, hcoef] using a.eventually_activity_near_cap (C := 4096) (by decide)
  · intro A _
    exact a.sparse_tilt_vanish reserve (root_paid a.K) (ρ := 229) (by norm_num)
      (.of_forall fun _ => ⟨(Real.exp_pos _).le, le_rfl⟩) A

end Erdos66.Roll.Production

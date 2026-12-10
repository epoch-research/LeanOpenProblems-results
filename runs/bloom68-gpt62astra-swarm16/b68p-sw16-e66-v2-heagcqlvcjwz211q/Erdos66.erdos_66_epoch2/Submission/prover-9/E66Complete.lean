import Submission.DesignRun
import Submission.E66Balanced
import Submission.RunFarBackup
import Submission.E66Endgame

/-! # Existence of a set with logarithmic binary representation function -/
namespace Erdos66
open Filter Real AdditiveCombinatorics
open scoped Topology Sampler

/-- The scheduled world has a sample in the intersection of the full-measure
balanced and unbalanced estimates. Its ordered representation function has
limit constant one after logarithmic normalization. -/
theorem logarithmic_basis : ∃ A : Set ℕ,
    Tendsto (fun n ↦ (sumRep A n : ℝ) / log n) atTop (𝓝 1) := by
  obtain ⟨R⟩ := Design.scheduled (fun _ ↦ 0)
  exact exists_set_of_window_estimates R.world
    (fun b n ω ↦ (WorldNear.core R.world (RunNearSlice.pool R b) n ω : ℝ))
    (Balanced.ae_estimate R) (RunFarBackup.ae_far_estimate R)

end Erdos66

import Submission.AnchorConclude
import Submission.LightBranch
import Submission.Erdos571AnchorTransfer

/-! # The upper step for powers of the two-apex subdivision -/

namespace Erdos571.Anchor

/-- The dichotomy on paths supplies the uniform link bound for the upper step. -/
theorem anchored_step : Step := by
  intro R A _ _ T c t p hc hroot _ hconn β h0 h1 hold
  have h := AnchorTransfer.isBigO_of_link_bound (RootPower.graph T p)
    (RootPower.graph (AnchorGraph.graph T c t) p) (t+1) (Nat.succ_pos _)
    β h0 h1 hold (LightBranch.power_link_bound T c t p hc hroot hconn)
  have heq : ((t+1 : ℕ) : ℝ) + 1 = (t : ℝ) + 2 := by push_cast; ring
  simpa only [heq,Upper] using h

end Erdos571.Anchor

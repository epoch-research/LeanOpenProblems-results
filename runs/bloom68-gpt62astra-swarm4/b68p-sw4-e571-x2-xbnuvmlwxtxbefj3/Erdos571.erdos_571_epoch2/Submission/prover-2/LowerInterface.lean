import Submission.PowerLower
import Submission.Realization

/-! # The disjoint-power lower bound in the realization interface -/

namespace Erdos571.Realization

/-- A good template satisfies the covering and positivity hypotheses of the lower bound. -/
theorem lower : LowerRule := by
  intro r a s F g
  have hb : ((a + s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.edge_pos.ne'
  simpa only [add_div, div_self hb] using Lower.disjoint_power_lower F g.edge_pos g.cover

end Erdos571.Realization

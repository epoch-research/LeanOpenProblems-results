import Submission.FiberWays

/-! # A list-range form of the physical DP span -/

namespace Erdos66.Roll.Chart

variable {κ : Type*} (c : Chart) (left right : κ → Key)

theorem dpSpan_eq_map_range' (lo d : ℕ) :
    c.dpSpan left right lo d = (List.range' lo d).map (c.dpSlot left right) := by
  induction d generalizing lo with
  | zero => simp [dpSpan]
  | succ d ih => rw [dpSpan, List.range'_succ, List.map_cons, ih]

theorem dpSpan_zero_eq_map_range (d : ℕ) :
    c.dpSpan left right 0 d = (List.range d).map (c.dpSlot left right) := by
  rw [List.range_eq_range', c.dpSpan_eq_map_range' left right]

end Erdos66.Roll.Chart

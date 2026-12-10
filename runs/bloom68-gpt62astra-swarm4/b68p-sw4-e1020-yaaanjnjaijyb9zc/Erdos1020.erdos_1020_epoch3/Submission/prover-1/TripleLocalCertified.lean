import Submission.TripleLocal
import Submission.Local3

/-! # Certified rank-three two-layer inequality for at least three blocks -/

namespace Erdos1020.TripleLocal

/-- The unshifted two-layer tradeoff on the critical ground set of `3*s+2` vertices. -/
theorem twoLayer (s : ℕ) (hs : 3 ≤ s) : LayerReduction.TwoLayer 3 (s+1) :=
  twoLayer_of_local @Local3.weighted s hs

end Erdos1020.TripleLocal

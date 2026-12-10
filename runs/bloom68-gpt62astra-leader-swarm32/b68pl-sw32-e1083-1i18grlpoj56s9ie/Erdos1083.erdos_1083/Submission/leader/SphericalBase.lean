import Submission.SphericalEstimate
import Submission.DimensionCap

/-! # The two-sphere base case of distance dimension induction -/

namespace Erdos1083.SphericalBase

/-- The exact spherical dimension-two induction input, for chord distances. -/
theorem spherical_two : DimensionCap.Spherical 2 := by
  intro ε hε
  simpa only [Nat.cast_ofNat, show (2:ℝ)/2=1 by norm_num] using SphericalInstance.sphere_bound hε

end Erdos1083.SphericalBase

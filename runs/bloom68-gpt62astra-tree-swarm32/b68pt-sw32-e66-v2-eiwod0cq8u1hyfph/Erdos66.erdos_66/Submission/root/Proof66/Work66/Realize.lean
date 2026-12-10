import Submission.Proof66.Work66.MasterGlue
import Submission.Proof66.Work66.NearBridge
import Submission.Proof66.Work66.StageMass

/-!
# A set with logarithmic two-summand representation count

`master_exists` constructs a mixed-radix layout with parabolic masks over finite
prime fields. The signs of the masks control their mean on tag antidiagonals;
the colors separate the two roots of a regular query. `near_nominal_asymptotics`
transfers the resulting complete-period means to natural-number stage intervals,
using the weights of `Erdos66Profile`.

`Master.realizes_log` samples one state per cell. For regular pairs its tail
estimate is union-bounded over the much smaller set of distinct target profiles.
For the remaining pairs, the bounds suffice even for a union over the actual
target integers. The summability argument thus gives an ordinary limit.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66
open Filter AdditiveCombinatorics
open scoped Topology

theorem exists_log_rep : ∃ A : Set ℕ,
    Tendsto (fun n => (sumRep A n : ℝ) / Real.log n) atTop (𝓝 1) := by
  obtain ⟨m⟩ := master_exists
  apply m.realizes_log
  obtain ⟨hav,hgood,hbad⟩ := m.L.near_nominal_asymptotics m.scaleControl m.nearInputs m.width_atTop
  refine ⟨hav,?_,?_⟩
  · filter_upwards [hgood] with j hj i hi n hn using hj n hn i hi
  · filter_upwards [hbad] with j hj i hi n hn using hj n hn i hi

end E66

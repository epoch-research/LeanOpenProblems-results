import Submission.Proof.SplitCore10
import Submission.Proof.FarLink10

/-! # Unconditional signed anomaly concentration on the true middle grid -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Split10

theorem compact : Compact := compact_of_far FarLink10.base_loss

#print axioms compact
end Erdos970.Split10

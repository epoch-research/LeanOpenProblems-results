import Submission.Proof.NonDirectJoin4
import Submission.Proof.PaidDirect28
import Submission.Proof.HostShut23

/-! # The structured-host estimate with both physical discrepancy branches. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.StructuredHost31

theorem bill : Lite23.Bill := Cell4.bill_of_direct PaidDirect28.verified

theorem retained : Graft23.Retained := Graft23.retained_of_bill bill

theorem cap : Origin13.StructuredCap := HostShut23.cap bill

end Erdos970.StructuredHost31

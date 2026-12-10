import Submission.Proof.EArm23
import Submission.Proof.LinkLite23
import Submission.Proof.LocalCapOrigin13

/-! The structured local cap in the normalized interval. All algebraic, mass,
geometry-to-density and tag-selection inputs are proved on actual declarations;
the remaining assumption is solely the signed analytic sum over retained cells. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.HostShut23

theorem cap : Lite23.Bill → Origin13.StructuredCap := fun bill ↦
  Origin13.structured_of_local_cap (Host20.paired_exit Host20.verified_front Euler23.arm_law)
    (Graft23.signed_of_bill bill)

/-- A direct variant for an analysis package giving the one-sided combined shell. -/
theorem cap_of_retained : Graft23.Retained → Origin13.StructuredCap := fun bound ↦
  Origin13.structured_of_local_cap (Host20.paired_exit Host20.verified_front Euler23.arm_law)
    (Graft23.signed_of_retained bound)

#print axioms cap
#print axioms cap_of_retained
end Erdos970.HostShut23

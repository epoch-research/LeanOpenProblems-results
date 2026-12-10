import Submission.Proof.PrincipalMode14
import Submission.Proof.Thin7
import Submission.Proof.ComplexCut19

/-! The Abel cutoff supplies the thin-strip estimate for the principal mode. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Actual14

theorem strip : PrincipalMode14.ThinStrip := by
  intro K c δ ε hK hc hδ hε
  exact Thin7.strip_eventually_of_cut AbelResidue19.zeta_cutoff K c δ ε hK.le hc hδ hε

end Erdos970.Actual14

import Submission.Proof.JointCapture13
import Submission.Proof.StructuredHost31
import Submission.Proof.TheJoin26

/-! # Uniform quadratic bound for the Jacobsthal function -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Finish26

theorem quadratic :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (Erdos970.packedJacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  obtain ⟨_, _, hb, _, hd, _, hk, hit⟩ := JointCapture13.verified
  exact TheJoin26.of_receipts hb hd hk StructuredHost31.cap hit

end Erdos970.Finish26

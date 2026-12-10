import Submission.Proof.BookFace20
import Submission.Proof.CloseArm20

/-! Local endpoint directly on a positive proportion of actual hosted pairs. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.HostArm20

lemma Feed.toDense {δ : ℝ} {w N Q U : ℕ} {C r : ℕ→ℤ} {h : ℚ}
    {D E : Finset ℕ} {S : Finset (ℕ×ℕ)} (F : Feed δ w N Q U C r h D E S) (hδ : 0≤δ) :
    Dense (δ/2) w N (max Q U) (S.image Prod.fst) h r := by
  have hpop : 1/2*(N:ℝ)*(∏p∈w.primesLE, (1-(p:ℝ)⁻¹))≤D.card := by linarith [F.card]
  simpa only [one_div,mul_inv_cancel_right₀,←div_eq_mul_inv] using dense_left_of_edges C r F.dlive F.elive hδ F.dsub hpop F.rough F.compat F.sub F.dense F.hosted

end Erdos970.HostArm20

import Submission.Proof.Work.SecondaryActual28
import Submission.Proof.Work.SecLowActual28

/-! # Final selected-flag split-null exit, paid by the actual narrow joint gate -/
namespace Erdos1083.SecondaryExit29

theorem of_gate {d e L : ℕ} {ε : ℝ} (he : 2 ≤ d-e) (hepos : 0 < e)
    (hL : 2 ≤ L) (hε : 0 < ε) (calls : PolarJoint19.SplitGate d e 0) (fmt : ℕ) :
    ∃ (out : ℕ) (A : ℝ), 0 ≤ A ∧ Rule d e L fmt out ε A :=
  of_low he fmt (SecLow28.low_of_gate hepos (by omega) hL hε calls)

end Erdos1083.SecondaryExit29

import Submission.Proof.Work.SecLowType28
import Submission.Proof.Work.NativeLow16

/-! .                                                    -/

namespace Erdos1083.SecLow28

/-- .                                                                         -/
theorem low_of_gate {d e L : ℕ} {ε : ℝ} (he : 0 < e) (ht : e+1 < d) (hL : 2 ≤ L)
    (hε : 0 < ε) (calls : PolarJoint19.SplitGate d e 0) : ∃ C : ℝ, 0 < C ∧ LowRule d e L ε C := by
  obtain ⟨C,hC,run⟩ := NativeLow16.selected he ht hL hε calls
  refine ⟨C,hC,?_⟩
  intro i X Y T S hs hj E mask ends marks
  exact (run i T S hs hj E mask ends marks).2.1

end Erdos1083.SecLow28

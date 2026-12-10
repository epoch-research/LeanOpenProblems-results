import Submission.Proof.Work.RankFiveSceneRule1
import Submission.Proof.Work.RankFiveProvider1

/-! # The actual one-sided rank-five secondary split price -/

namespace Erdos1083.RankFiveRule1

theorem regular_rows {d e : ℕ} {ε : ℝ} (D : ℕ) (he : 2 ≤ d-e) (hepos : 0 < e)
    (hε : 0 < ε) (calls : PolarJoint19.SplitGate d e 0) :
    ∃ C : ℝ, 0 < C ∧ Rule D d e ε C :=
  of_five he hepos (menu_of_gate (degree D d e) (probe D d e) (by omega) hε calls)

end Erdos1083.RankFiveRule1

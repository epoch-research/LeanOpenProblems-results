import Submission.Proof.Work3.NegExitPrice3
import Submission.Proof.Work.NegExit20
import Submission.Proof.Work.NegForest13

/-! # The bare negative branch, for every pair of budgets with `2 ≤ a ≤ b`

The first cut and the actual-blue second pass retain the strict packets. The
surviving walls and nonpositive chart assignments have independent same-parent
exit prices. The only inductive input is the ordinary bill on the strict leaves. -/

namespace Erdos1083.NegBranch3
open PolarClaims5 PolarForest32

theorem branch {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε)
    (bill : DirtyBill (termFamily RealCanon .neg a b 0 0) ε) : TermClaim RealCanon .neg a b 0 0 ε :=
  NegExitPrice3.finish ha hab hε (NegForest13.change_exits ha hab hε (NegExit20.route ha hab)) bill

end Erdos1083.NegBranch3

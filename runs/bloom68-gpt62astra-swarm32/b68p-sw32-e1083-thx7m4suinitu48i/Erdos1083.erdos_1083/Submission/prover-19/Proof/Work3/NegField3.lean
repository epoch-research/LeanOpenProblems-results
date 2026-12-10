import Submission.Proof.Work.JointCalls19
import Submission.Proof.Work3.NegBranch3

/-! The bare negative step needs only the strict-leaf bill, not the recursive calls. -/

namespace Erdos1083.NegField3

theorem neg : PolarJoint19.BareStep .neg :=
  fun _ _ hab ha _ _ hε bill => NegBranch3.branch ha hab hε bill

end Erdos1083.NegField3

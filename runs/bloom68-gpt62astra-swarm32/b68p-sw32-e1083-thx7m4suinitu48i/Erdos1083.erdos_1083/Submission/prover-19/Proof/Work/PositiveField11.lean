import Submission.Proof.Work.PositiveMaster11
import Submission.Proof.NativeGeometry29
import Submission.Proof.Work.NativeCovers11
import Submission.Proof.Work.PrimaryActual7
import Submission.Proof.Work.RankFiveMeet1
import Submission.Proof.Work.SecondaryGate28

/-! # Positive split field of the joint polar induction -/
namespace Erdos1083.PositiveField11

theorem positiveSplit : PolarJoint19.PositiveSplit := by
  apply PositiveMaster11.of_licensed
  intro d e f L ε he hf ep hL hε calls
  apply NativeGeometry29.geometry_of_rules _ ep he hf hε.le
  · exact fun fmt => NativeCovers11.uniform (2*d+1) fmt
  · exact fun Q => PrimarySite7.primary_rule Q he hf hL hε calls
  · intro hf0 Q; subst f
    exact RankFiveRule1.regular_rows Q he ep hε calls
  · intro hf0 Q; subst f
    exact SecondaryExit29.of_gate he ep hL hε calls Q

end Erdos1083.PositiveField11

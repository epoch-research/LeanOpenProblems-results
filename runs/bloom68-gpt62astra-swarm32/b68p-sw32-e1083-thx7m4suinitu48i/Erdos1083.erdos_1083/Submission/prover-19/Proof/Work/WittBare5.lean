import Submission.Proof.Work.WittFinishWitness5
import Submission.Proof.Work.WittFinishRoots5
import Submission.Proof.Work.NativeHighLite9
import Submission.Proof.Work.SafePackets24

/-! The bare Witt callback with both the root cover and the native-high bill discharged. -/
namespace Erdos1083.WittBare5

theorem branch : PolarJoint19.BareStep .witt :=
  WittFinish5.bareStep14 WittFinish5.nonsingularRoots18 fun ha hab hε bill =>
    NativeHighLite9.affordable ha hab hε
      (Safe26.provider_of_schedule _ (by omega) (by omega) hε) bill

end Erdos1083.WittBare5

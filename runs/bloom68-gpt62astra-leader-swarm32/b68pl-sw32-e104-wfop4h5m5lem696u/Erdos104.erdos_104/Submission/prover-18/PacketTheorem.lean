import Submission.PacketSplitBound
import Submission.PacketField

/-! # The local packet test for complex function fields

Normalized separation representatives cost at most quadratic size in the
horizontal degree (with a constant depending only on the vertical degree).
No sheet, model, slope-genericity, or Newton-face hypothesis is needed in
addition to the original `PacketTest` definition. -/

namespace Erdos104.PacketTheorem

theorem packet_test {F : Type*} [Field F] [Algebra ℂ F] (hF : TauCeti.IsFunctionField ℂ F) (b : ℕ) :
    JetInterpolation.TC.PacketTest ℂ F b ((b+1)*(4*b+2)) :=
  PacketField.of_split hF (fun K _ => PacketBridge.splitBound K F) b

end Erdos104.PacketTheorem

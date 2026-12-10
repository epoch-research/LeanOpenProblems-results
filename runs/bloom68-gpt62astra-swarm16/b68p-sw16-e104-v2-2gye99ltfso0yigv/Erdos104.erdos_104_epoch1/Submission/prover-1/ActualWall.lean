import Submission.F96SupportWallLaw
import Submission.ComplexPackets
namespace Erdos104.F96SupportLift
theorem actualWall : RawWall := by
  intro E es a b c q m n j F hf hm eq ha hb hc dense hi hg
  exact ComplexPackets.law es a b c q F hf hm eq ha hb hc dense hi hg
end Erdos104.F96SupportLift

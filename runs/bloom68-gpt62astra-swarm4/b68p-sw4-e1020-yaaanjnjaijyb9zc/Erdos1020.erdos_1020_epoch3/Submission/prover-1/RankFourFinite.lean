import Submission.FlowK3
import Submission.FlowK4
import Submission.FlowK5
import Submission.FlowK6
import Submission.FlowK7
import Submission.FlowK8
import Submission.FlowK9
import Submission.FlowK10
import Submission.FlowK11
import Submission.FlowK12
import Submission.FlowK13
import Submission.FlowK14
import Submission.FlowK15
import Submission.FlowK16
import Submission.FlowK17
import Submission.FlowK18
import Submission.FlowK19
import Submission.FlowK20
import Submission.FlowK21
import Submission.FlowK22
import Submission.FlowK23
import Submission.FlowK24
import Submission.FlowK25
import Submission.FlowK26
import Submission.FlowK27
import Submission.FlowK28
import Submission.FlowK29
import Submission.FlowK30

/-! # The exact finite rank-four two-layer bound, for `3 ≤ k ≤ 30`. -/

namespace Erdos1020.LayerReduction

/-- Finite global rank-four tradeoff; no hypothesis on panels or extremizers. -/
theorem twoLayer_four_of_finite {k : ℕ} (hk : 3 ≤ k) (hK : k ≤ 30) : TwoLayer 4 k := by
  interval_cases k
  · exact RankFourFlow.K3.twoLayer
  · exact RankFourFlow.K4.twoLayer
  · exact RankFourFlow.K5.twoLayer
  · exact RankFourFlow.K6.twoLayer
  · exact RankFourFlow.K7.twoLayer
  · exact RankFourFlow.K8.twoLayer
  · exact RankFourFlow.K9.twoLayer
  · exact RankFourFlow.K10.twoLayer
  · exact RankFourFlow.K11.twoLayer
  · exact RankFourFlow.K12.twoLayer
  · exact RankFourFlow.K13.twoLayer
  · exact RankFourFlow.K14.twoLayer
  · exact RankFourFlow.K15.twoLayer
  · exact RankFourFlow.K16.twoLayer
  · exact RankFourFlow.K17.twoLayer
  · exact RankFourFlow.K18.twoLayer
  · exact RankFourFlow.K19.twoLayer
  · exact RankFourFlow.K20.twoLayer
  · exact RankFourFlow.K21.twoLayer
  · exact RankFourFlow.K22.twoLayer
  · exact RankFourFlow.K23.twoLayer
  · exact RankFourFlow.K24.twoLayer
  · exact RankFourFlow.K25.twoLayer
  · exact RankFourFlow.K26.twoLayer
  · exact RankFourFlow.K27.twoLayer
  · exact RankFourFlow.K28.twoLayer
  · exact RankFourFlow.K29.twoLayer
  · exact RankFourFlow.K30.twoLayer

end Erdos1020.LayerReduction

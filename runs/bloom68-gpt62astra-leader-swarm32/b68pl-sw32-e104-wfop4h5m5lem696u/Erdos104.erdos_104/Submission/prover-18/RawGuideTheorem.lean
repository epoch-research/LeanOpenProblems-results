import Submission.RawGuideCore
import Submission.PacketTheorem

/-! # Uniform contact count for degree- and genus-controlled complex curves -/

namespace Erdos104.JetInterpolation.TC

/-- Uniform capacity/density version of the scalar contact quota. -/
theorem rawGuide (q K : ℕ) (hq : 0 < q) (hK : 0 < K) : ∃ A, CurveDiagram.RawGuide q K A :=
  ⟨guideSize q K, rawGuide_of_packets q K hq hK (fun hF b => PacketTheorem.packet_test hF b)⟩

end Erdos104.JetInterpolation.TC

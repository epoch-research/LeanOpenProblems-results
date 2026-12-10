import Submission.P2Analytic.Classes
import Submission.P2Analytic.Transfer
import Submission.HN12.MeasurableRim
import Submission.HN3.NoBinary

/-! # Exclusion of a five-coloring of the unit-distance plane -/

namespace Erdos508
open SimpleGraph
open scoped HNSumNull

/-- Any putative proper five-coloring has a measurable proper replacement. The
rim construction and the open-mask obstruction contradict each other on that replacement. -/
theorem no_five_plane : (UnitDistancePlaneGraph Set.univ).chromaticNumber ≠ 5 := by
  apply P2Analytic.not_eq_five_of_no_proper
  rintro ⟨c, hc⟩
  obtain ⟨d, hd, hp⟩ := P2Analytic.proper_measurable_of_proper c hc
  obtain ⟨hue, hinj, x, _, g, b, H⟩ := HNMeasurableRim.exists_binary HNSumNull.circleHaar hd hp
  exact HN3.no_binary_rim H hinj hd hp

end Erdos508

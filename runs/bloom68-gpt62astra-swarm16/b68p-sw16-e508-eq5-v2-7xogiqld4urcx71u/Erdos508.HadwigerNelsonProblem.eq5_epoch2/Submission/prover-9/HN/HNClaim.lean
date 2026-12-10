import Submission.HN.HNFromEq
import Submission.HN.HN12.MeasurableRim
import Submission.HN.R16BinaryContradiction

/-! # No proper five-coloring of the unit-distance plane -/

open scoped HNSumNull

/-- A five-coloring would give a measurable proper five-coloring. Its shrinking-disk
profiles force an alternating binary palette on a unit circle, but such a palette's
mixed sums cannot carry the induced three-coloring. -/
theorem HNClaim.not_eq5 :
    (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber ≠ 5 := by
  intro h
  obtain ⟨c,hc,hp⟩ := HNFromEq.exists_measurable_five h
  obtain ⟨hue,hinj,x,_,g,b,H⟩ := HNMeasurableRim.exists_binary HNSumNull.circleHaar hc hp
  exact R16Mask.BinaryRim.false_of_proper H hinj hc hp

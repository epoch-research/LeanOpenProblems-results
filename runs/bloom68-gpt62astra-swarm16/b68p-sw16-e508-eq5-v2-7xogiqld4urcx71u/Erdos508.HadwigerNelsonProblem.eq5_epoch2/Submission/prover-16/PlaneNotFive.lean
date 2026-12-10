import Submission.P2Analytic.Classes
import Submission.P2Analytic.Transfer
import Submission.HN12.MeasurableRim
import Submission.R16BinaryContradiction

/-! # Obstruction to five colors on the unrestricted plane unit graph -/
namespace Erdos508
open SimpleGraph MeasureTheory

theorem plane_not_colorable_five : ¬ (UnitDistancePlaneGraph Set.univ).Colorable 5 := by
  rintro col
  obtain ⟨c, hproper⟩ := P2Analytic.exists_proper_of_colorable col
  obtain ⟨d, hd, hdproper⟩ := P2Analytic.proper_measurable_of_proper c hproper
  let : MeasurableSpace Circle := borel Circle
  let : BorelSpace Circle := ⟨rfl⟩
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨hue, hi, x, hx, g, b, H⟩ := HNMeasurableRim.exists_binary μ hd hdproper
  exact H.false_of_proper hi hd hdproper

end Erdos508

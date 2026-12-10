import FormalConjecturesUtil
import Submission.Integration.Disproof
import Submission.HNCat.Geometric
import Submission.HNCat.NoC4
import Submission.HNCat.PinLimit

/-!
# Erdős Problem 508

*Reference:* [erdosproblems.com/508](https://www.erdosproblems.com/508)

proven by considering the [Moser-Spindel graph]
or the [Golomb graph]
*At least 4 colors are required:* [Moser-Spindel graph](https://de.wikipedia.org/wiki/Moser-Spindel)
*At least 4 colors are required:* [Golomb graph](https://en.wikipedia.org/wiki/Golomb_graph)
*At least 5 colors are required:* [de Grey 2018](https://arxiv.org/abs/1804.02385)
-/

open SimpleGraph
open scoped EuclideanGeometry

namespace Erdos508

scoped notation "χ(ℝ²)" => SimpleGraph.chromaticNumber (UnitDistancePlaneGraph Set.univ)

/--
The Hadwiger–Nelson problem asks: How many colors are required to color the plane
such that no two points at distance 1 from each other have the same color?
-/
theorem HadwigerNelsonProblem.eq5 :
    χ(ℝ²) = 5 := by
  sorry

end Erdos508

theorem Erdos508.HadwigerNelsonProblem.eq5.disproof : ¬ (type_of% @Erdos508.HadwigerNelsonProblem.eq5) := by
  apply Submission.Integration.disproof_of_no_complex_core
  rintro ⟨O, ho, hd, hi⟩
  obtain ⟨M⟩ := HNCat.PinLimit.model_of_opens O ho hd hi
  exact HNCat.Geometric.false_of_no4 M fun o =>
    HNCat.NoC4.free M o (HNCat.Seams.linkGraph M o) (fun h => h)

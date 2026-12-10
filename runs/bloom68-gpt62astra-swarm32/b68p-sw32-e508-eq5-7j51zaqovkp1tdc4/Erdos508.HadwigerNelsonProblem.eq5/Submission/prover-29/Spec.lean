import FormalConjecturesUtil
import Submission.Radial29.MasksOfProper
import Submission.Masks29.OpenOfMeasurable
import Submission.Geo29.GridContradiction10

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
  intro h
  obtain ⟨g⟩ : (UnitDistancePlaneGraph Set.univ).Colorable 5 :=
    chromaticNumber_le_iff_colorable.mp h.le
  let f : ℂ → (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := fun z =>
    ⟨Complex.orthonormalBasisOneI.repr z, Set.mem_univ _⟩
  have hc (x y : ℂ) (hxy : dist x y = 1) : g (f x) ≠ g (f y) := by
    apply g.valid
    change dist (Complex.orthonormalBasisOneI.repr x) (Complex.orthonormalBasisOneI.repr y) = 1
    simpa using hxy
  obtain ⟨O, ho, hd, hdis, hi⟩ :=
    Reg29.open_of_measurable (Reg29.masks_of_proper (fun z => g (f z)) hc)
  exact GridContradiction10.no_dense_open O ho hd hdis hi

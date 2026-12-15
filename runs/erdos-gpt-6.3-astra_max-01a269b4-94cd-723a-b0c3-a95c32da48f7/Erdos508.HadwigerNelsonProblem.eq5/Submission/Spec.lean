import FormalConjecturesUtil
import Submission.Extract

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
  have hc : (UnitDistancePlaneGraph Set.univ).Colorable 5 := by
    apply chromaticNumber_le_iff_colorable.mp
    simpa using h.le
  obtain ⟨C⟩ := hc
  let p : HN.Harm.A → (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun z => ⟨Complex.orthonormalBasisOneI.repr (z : ℂ), Set.mem_univ _⟩
  apply HN.Harm.impossible (fun z => C (p z))
  intro z w hzw
  apply C.valid
  change dist (Complex.orthonormalBasisOneI.repr (z : ℂ))
    (Complex.orthonormalBasisOneI.repr (w : ℂ)) = 1
  rw [Complex.orthonormalBasisOneI.repr.isometry.dist_eq, dist_eq_norm]
  exact hzw

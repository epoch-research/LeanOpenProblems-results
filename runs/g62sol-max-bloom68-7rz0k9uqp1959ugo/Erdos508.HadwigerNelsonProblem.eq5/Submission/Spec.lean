import FormalConjecturesUtil
import Submission.HN.OpenNormalize
import Submission.HN.RegularizeFactor
import Submission.HN.Winding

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
  intro he
  have hc : (SimpleGraph.UnitDistancePlaneGraph Set.univ).Colorable 5 :=
    SimpleGraph.chromaticNumber_le_iff_colorable.1 (by simpa only [Nat.cast_ofNat] using he.le)
  obtain ⟨c⟩ := hc
  let e := Complex.orthonormalBasisOneI.repr
  let v (x : ℂ) : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := ⟨e x, Set.mem_univ _⟩
  have h : ∃ c' : ℂ → HN.Label, ∀ x y : ℂ, Dist.dist x y = 1 → c' x ≠ c' y := by
    refine ⟨fun x ↦ c (v x), fun x y hxy ↦ c.valid ?_⟩
    change Dist.dist (e x) (e y) = 1
    exact (e.isometry.dist_eq x y).trans hxy
  obtain ⟨P⟩ := (HN.OpenNormalize.ordinary_iff_paint HN.OpenNormalize.closedTransfer).1 h
  exact HN.Winding.no_dense_open_paint P

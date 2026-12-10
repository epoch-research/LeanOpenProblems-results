import FormalConjecturesUtil
import Submission.Reg29.OpenOfProper
import Submission.Shell22Join
import Submission.GridJoin25
import Submission.Reduction32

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
  obtain ⟨c, hc⟩ := Reduction32.properComplex_of_eq_five h
  obtain ⟨O, ho, hd, hdis, hind⟩ := Reg29.open_of_proper c hc
  let C : Shell20.Cover (Fin 5) := ⟨O, ho, hind, Topo5.covers_of_dense hd⟩
  exact Piece17.no_open_of_grid GridJoin25.squareRefuter C.O C.opn C.cov C.ind C.Γ
    (Topo5.edge_closed C.O)
    (fun p => ((Shell22Join.pure C hdis).active_connected p).preconnected)
    (fun _ hQ => Shell22Join.finite_cyclic C hdis (Shell22Join.noSquare4 C) hQ)
    (fun p => by
      have he : Piece17.armGraph Set.univ C.Γ p = Shell22Join.arms C p := by
        ext a b
        rw [Piece17.arm_adj, Set.univ_inter]
        rfl
      rw [he]
      exact Shell22Join.arm_forest C hdis (Shell22Join.noSquare4 C) p)

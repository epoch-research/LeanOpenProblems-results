import Submission.Replica17.Radial.Law
import Submission.Replica17.Measure.Bridge
import Submission.Replica17.Shell.Open

/-! From an unrestricted coloring to a forbidden open cover. -/
namespace End17
open MeasureTheory Set

theorem plane_five_false_of_grid (grid : Piece17.SquareRefuter)
    (c : ℂ → Fin 5) (hc : ∀ x y, dist x y = 1 → c x ≠ c y) : False := by
  obtain ⟨Ω, mΩ, μ, hprob, X, F, hX, hp, hcont, hcov⟩ := Replica17Radial.law_of_coloring c hc
  have : IsProbabilityMeasure μ := hprob
  obtain ⟨O,ho,hd,hdis,hind⟩ := exists_dense_open_of_regular_process μ X hX ⟨F,hcont,hcov⟩
    (fun x y e => Filter.Eventually.of_forall fun ω => hp ω x y e)
  exact Replica17Shell.open_refuter_assuming_grid grid O ho hd hdis hind

theorem properComplex_of_eq_five (h : (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber = 5) :
    ∃ c : ℂ → Fin 5, ∀ x y : ℂ, dist x y = 1 → c x ≠ c y := by
  obtain ⟨g⟩ : (SimpleGraph.UnitDistancePlaneGraph Set.univ).Colorable 5 :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp h.le
  let f : ℂ → (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun z => ⟨Complex.orthonormalBasisOneI.repr z, Set.mem_univ _⟩
  refine ⟨fun z => g (f z), fun x y hxy => g.valid ?_⟩
  change dist (Complex.orthonormalBasisOneI.repr x) (Complex.orthonormalBasisOneI.repr y) = 1
  simpa using hxy

end End17

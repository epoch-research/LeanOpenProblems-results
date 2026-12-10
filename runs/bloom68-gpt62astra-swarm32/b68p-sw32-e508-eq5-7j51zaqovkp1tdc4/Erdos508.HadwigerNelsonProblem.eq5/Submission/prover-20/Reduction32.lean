import FormalConjecturesUtil

namespace Reduction32

theorem properComplex_of_eq_five (h : (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber = 5) :
    ∃ c : ℂ → Fin 5, ∀ x y : ℂ, dist x y = 1 → c x ≠ c y := by
  obtain ⟨g⟩ : (SimpleGraph.UnitDistancePlaneGraph Set.univ).Colorable 5 :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp h.le
  let f : ℂ → (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := fun z =>
    ⟨Complex.orthonormalBasisOneI.repr z, Set.mem_univ _⟩
  refine ⟨fun z => g (f z), fun x y hxy => g.valid ?_⟩
  change dist (Complex.orthonormalBasisOneI.repr x) (Complex.orthonormalBasisOneI.repr y) = 1
  simpa using hxy

end Reduction32

import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.UnitDistancePlaneGraph
import Submission.Live24
open SimpleGraph
namespace HN
lemma live_of_plane_chromatic_le {k : ℕ}
    (hχ : (UnitDistancePlaneGraph Set.univ).chromaticNumber ≤ k) (K : IntermediateField ℚ ℂ) :
    Nonempty (Live K k) := by
  classical
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hχ
  let j (z : K) : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨Complex.orthonormalBasisOneI.repr z, Set.mem_univ _⟩
  exact ⟨⟨fun z ↦ c (j z), fun x y h ↦ c.valid (by
    change dist (Complex.orthonormalBasisOneI.repr (x:ℂ)) (Complex.orthonormalBasisOneI.repr (y:ℂ)) = 1
    rwa [LinearIsometryEquiv.dist_map, dist_eq_norm])⟩⟩

instance countable_alg_complex24 : Countable (algebraicClosure ℚ ℂ) := by
  apply Set.Countable.to_subtype
  exact (Algebraic.countable ℚ ℂ).mono (fun _ hx => mem_algebraicClosure_iff.mp hx)

/-- The precise chromatic-number assumption of the conjecture gives the stationary
probability law on `ℂ`'s algebraic subfield. -/
theorem liveLaw_of_plane_chromatic_le {k : ℕ} (h : (UnitDistancePlaneGraph Set.univ).chromaticNumber ≤ k) :
    ∃ μ : MeasureTheory.ProbabilityMeasure (Live (algebraicClosure ℚ ℂ) k),
      (∀ a, MeasureTheory.MeasurePreserving (Live.shift a) (μ : MeasureTheory.Measure (Live (algebraicClosure ℚ ℂ) k)) μ) ∧
      (∀ u hu, MeasureTheory.MeasurePreserving (Live.rotate u hu) (μ : MeasureTheory.Measure (Live (algebraicClosure ℚ ℂ) k)) μ) := by
  letI := live_of_plane_chromatic_le h (algebraicClosure ℚ ℂ)
  exact Live.invariantLaw
end HN

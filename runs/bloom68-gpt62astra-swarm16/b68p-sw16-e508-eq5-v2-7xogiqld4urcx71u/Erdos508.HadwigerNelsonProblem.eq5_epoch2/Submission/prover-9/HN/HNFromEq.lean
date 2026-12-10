import Submission.HN.P2Analytic.Classes
import Submission.HN.P2Analytic.Transfer

/-! # From chromatic number five to a measurable proper five-coloring -/

open SimpleGraph MeasureTheory

theorem HNFromEq.exists_measurable_five
    (hχ : (UnitDistancePlaneGraph Set.univ).chromaticNumber = 5) :
    ∃ c : ℂ → Fin 5, AEMeasurable c volume ∧
      ∀ x y : ℂ, ‖x - y‖ = 1 → c x ≠ c y := by
  have hcol : (UnitDistancePlaneGraph Set.univ).Colorable 5 := by
    apply chromaticNumber_le_iff_colorable.mp
    rw [hχ]
    norm_num
  obtain ⟨c, hc⟩ := P2Analytic.exists_proper_of_colorable hcol
  exact P2Analytic.proper_measurable_of_proper c hc

#print axioms HNFromEq.exists_measurable_five

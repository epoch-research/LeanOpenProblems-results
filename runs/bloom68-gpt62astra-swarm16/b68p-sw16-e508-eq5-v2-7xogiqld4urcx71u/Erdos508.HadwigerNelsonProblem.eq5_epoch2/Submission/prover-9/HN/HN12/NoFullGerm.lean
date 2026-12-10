import Submission.HN.HN12.PureGerm
import Submission.HN.HN12.AllDouble
import Submission.HN.HN5.PanelAdapters

/-! In a measurable proper 5-coloring, all five colors cannot be essentially present
at the same point. The five vanishing annular traces need not be on common scales. -/

noncomputable section
namespace HNNoFullGerm
open Metric Set MeasureTheory HN5.Palette

/-- An exact physical coloring and Borel subset cores give a genuinely empty-in-measure
hue ball at every physical point. The hue and radius may depend on the point. -/
theorem exists_null_ball_of_cores {c : ℂ → Fin 5} {S : Fin 5 → Set ℂ} (C : ColorCores c S)
    (hp : ∀ x y, ‖x-y‖=1 → c x ≠ c y) (x : ℂ) :
    ∃ i, ∃ r>0, volume (S i ∩ ball x r) = 0 := by
  by_contra! hall
  have hmissing (i : Fin 5) : MissingAnnuli (S i) x (1/2) :=
    HNPureGerm.exists_missing_ann (C.measurable i) (C.independent hp i) (fun r hr => (hall i r hr).bot_lt)
  obtain ⟨P,hM,hper,h₂,ha,hr⟩ := exists_palette_of_missing_annuli (by norm_num : (0:ℝ)<1/2) C hp hmissing
  exact HNAllDouble.no_all_double_of_periodic x c hp P hM.aemeasurable hper h₂ ha hr

/-- Borel cores are not needed as hypotheses: every measurable five-coloring has
an actual hue fiber of measure zero on a ball at every point. -/
theorem exists_null_hue_ball {c : ℂ → Fin 5} (hc : AEMeasurable c volume)
    (hp : ∀ x y, ‖x-y‖=1 → c x ≠ c y) (x : ℂ) :
    ∃ i, ∃ r>0, volume ((c ⁻¹' {i}) ∩ ball x r) = 0 := by
  obtain ⟨S,C⟩ := ColorCores.exists_of_aemeasurable hc
  obtain ⟨i,r,hr,h₀⟩ := exists_null_ball_of_cores C hp x
  exact ⟨i,r,hr,(ae_eq_set_inter (C.ae_classes i) (ae_eq_refl (ball x r))).measure_eq.symm.trans h₀⟩

end HNNoFullGerm

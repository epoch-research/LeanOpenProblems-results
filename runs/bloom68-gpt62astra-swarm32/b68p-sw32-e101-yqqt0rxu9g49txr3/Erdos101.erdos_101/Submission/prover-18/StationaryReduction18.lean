import Submission.Scratch28.PaletteBridge
import Submission.NormalDeck18
import Submission.Scratch.OccurrenceDeck12

/-! # Reduction of the finite problem to the exclusion of a stationary model

The ordinary model used below has a full real observer action. In particular the
output carries the finite *named* replay condition, not merely positivity of the
intensity of an unmarked weak limit. The exclusion takes models on standard
Borel probability spaces in universe zero; these suffice for the construction.
-/
namespace Erdos101.StationaryReduction18
open E101FrontData Asymptotics Filter MeasureTheory Ordinary29
open OccurrenceGrid OccurrenceGrid.Physical
set_option synthInstance.maxSize 8192

/-- Any exclusion of the ordinary full-plane model rules out a countersequence of
finite sets in the original real plane. -/
theorem of_no_model
    (exclude : ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      [AddAction Ordinary29.Plane Ω] {μ : Measure Ω} [IsProbabilityMeasure μ],
      OrdinaryModel (AddMonoidHom.id Ordinary29.Plane) μ → False) :
    (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n:ℝ)^2) := by
  by_contra hn
  obtain ⟨P, ρ, hρ, ⟨D⟩⟩ := E101PaletteBridge.of_negation hn
  obtain ⟨C, _, κ, hκ, s, hs, R, hr, hR, ⟨d⟩⟩ := NormalDeck18.decks_of_family D hρ
  have ha : 0 < s/3 := by positivity
  let _ := action (slopeBound P) ha.ne'
  obtain ⟨ν, φ, O, _⟩ := deck_to_ordinary hs hκ hr hR d
  exact exclude O

end Erdos101.StationaryReduction18

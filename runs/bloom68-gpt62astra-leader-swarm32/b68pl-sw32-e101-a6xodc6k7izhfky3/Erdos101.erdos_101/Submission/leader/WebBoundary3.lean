import Submission.SpecBoundary14
import Submission.WebOrbit3

/-! Acyclic front boundary: failure of the official conjecture produces one and the same
stationary site-pointer/coordinate law, with the entire set of legal realizability tests
and a strictly positive event on which to use subsequent obstructions. -/
namespace Erdos101.WebBoundary3
open WebSequence3 WebWorld3 WebOrbit3 Filter MeasureTheory Asymptotics
noncomputable section

abbrev Goal := (fun n : ℕ => (SpecBoundary14.numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2)

def counterData (bad : ¬ Goal) : Data := ofCounter (SpecBoundary14.webs_of_failure bad)

/-- Additional arbitrary almost sure conditions can be demanded simultaneously, under
this *same* law. No different realizations are selected for different charts or signs. -/
theorem sample (s : Data) (q : Ω → Prop) (hq : ∀ᵐ ω ∂ law s, q ω) :
    ∃ ω ∈ (pointer s).hot, Good s ω ∧ q ω := by
  apply Measure.exists_mem_of_measure_ne_zero_of_ae (stage s).1.ne'
  apply ae_restrict_of_ae
  exact (stage s).2.and hq

theorem goal_of_no_data (no : ∀ _ : Data, False) : Goal := by by_contra h; exact no (counterData h)

theorem goal_of_no_hot (excluded : ∀ s : Data, ∀ᵐ ω ∂ law s, ω ∈ (pointer s).hot → Good s ω → False) : Goal := by
  apply goal_of_no_data
  intro s
  obtain ⟨ω,ho,hg,h⟩ := sample s _ (excluded s)
  exact h ho hg

end
end Erdos101.WebBoundary3

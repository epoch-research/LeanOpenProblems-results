import Submission.Finite
import Submission.Budget
import Submission.Compactness

/-! The diagonal budget forces three-colorability, first on finite graphs and
then on arbitrary graphs by finite-coloring compactness. -/
namespace E74
open SimpleGraph
universe u
variable {V : Type u}

theorem finite_colorable_of_counterBudget (G : SimpleGraph V) [Finite V]
    (h : ∀ s : Finset V, HasCut (on G (s : Set V)) (counterBudget s.card)) :
    G.Colorable 3 := by
  apply colorable_three_of_no_witness G
  rintro ⟨k, s, hk, hs, hbad⟩
  apply hbad
  apply (h s).mono_bound
  have hlt := counterBudget_lt (by omega : 0 < k) hs
  omega

theorem colorable_of_counterBudget (G : SimpleGraph V)
    (h : ∀ s : Finset V, HasCut (on G (s : Set V)) (counterBudget s.card)) :
    G.Colorable 3 := by
  apply colorable_of_finite_induced G 3
  intro s
  exact finite_colorable_of_counterBudget (G.induce (s : Set V))
    (Compactness.finset_on_budget_induce G (s : Set V) counterBudget h)

theorem chromaticNumber_ne_top_of_counterBudget (G : SimpleGraph V)
    (h : ∀ s : Finset V, HasCut (on G (s : Set V)) (counterBudget s.card)) :
    G.chromaticNumber ≠ ⊤ := by
  apply SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
  exact ⟨3, colorable_of_counterBudget G h⟩

end E74

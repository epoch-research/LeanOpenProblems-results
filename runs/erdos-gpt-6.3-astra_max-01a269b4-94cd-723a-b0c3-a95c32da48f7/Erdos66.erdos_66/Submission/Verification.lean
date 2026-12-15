import Submission.WeightBounds
import Submission.MeanBounds
import Submission.Test

/-! Uniform conditional concentration, subject to the graph entropy and
large-gap multiplicity estimates. -/
namespace Erdos66.Book
open Filter

theorem tests : TestLemma := by
  intro q W hW
  obtain ⟨A, hA, ht⟩ := test_ready q W hW
  filter_upwards [ht, sites q, weight_bounds q, mean_bounds q A hA] with b h₁ h₂ h₃ h₄
  intro B τ u μ hv
  exact h₁ B τ u μ (h₂ B hv) (h₃ B hv) (h₄ B hv)

end Erdos66.Book

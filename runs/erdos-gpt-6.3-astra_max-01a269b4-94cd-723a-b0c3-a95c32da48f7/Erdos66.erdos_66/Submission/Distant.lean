import Submission.Saving
import Submission.Suffix
import Submission.Ready
import Submission.LastCoin

/-! The two exceptional probabilities for the much earlier blocks. -/
namespace Erdos66.Book
open Filter

theorem far_step : FarStep := far_step_of_saving far_saving

theorem far_laws : FarLaws := by
  intro q
  obtain ⟨t, ht⟩ := far_ready far_step q
  refine ⟨t, ?_⟩
  filter_upwards [ht, far_coins q t] with b h1 h2
  intro B hv hr b₀
  exact ⟨h1 B hv hr b₀, h2 B hv b₀⟩

end Erdos66.Book

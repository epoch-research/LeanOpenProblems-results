import Submission.WCoarse
import Submission.Directional20

/-! # Directional seeds for the coarse port compiler -/

namespace Erdos713.Coarse

open scoped Classical

/-- Directional subdivision seeds supply the coarse compiler's seed, with no density loss. -/
theorem denseSeed20 (P T : Type*) [Fintype P] [Fintype T] : DenseSeed P T := by
  intro c C hc hC
  filter_upwards [Dir20.oriented_sub_seed P T C c hC hc] with n hs G hd U hU hmass
  obtain ⟨r, g, _, h⟩ := hs G hd U hU hmass
  exact ⟨r, g, fun p t => (h p t).1, fun p t => (h p t).2⟩

end Erdos713.Coarse

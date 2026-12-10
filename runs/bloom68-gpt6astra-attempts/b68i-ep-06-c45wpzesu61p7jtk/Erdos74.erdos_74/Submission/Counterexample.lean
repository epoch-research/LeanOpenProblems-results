import Submission.Schedule
import Submission.ShellColoring

/-! A slowly diverging edge-deletion budget that forces six-colorability. -/

namespace E74

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The inverse-growth budget is incompatible with infinite chromatic number. -/
theorem colorable_six_of_slowBudget (h : CutBudget G slowBudget) : G.Colorable 6 := by
  obtain ⟨F, h0, hmono, hcover, hneigh, hsmall⟩ := scheduled_covers_of_budget h
  exact colorable_six_of_covers G scale F h0 hmono hcover hneigh hsmall scale_cofinal

end E74

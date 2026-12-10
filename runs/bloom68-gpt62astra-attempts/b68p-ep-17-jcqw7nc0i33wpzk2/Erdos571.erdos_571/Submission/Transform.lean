import Submission.Power
import Submission.Upper
import Submission.TransformPower

namespace E571.Shape

/-- The anchored transform preserves the uniform-in-host bound at the new
exponent, for every positive number of copies with roots identified. -/
theorem step_good (T : Shape) (k : ℕ) (b : ℝ) (hb : 0 ≤ b) (hb' : b < 1) (h : T.Good b) :
    (T.step k).Good (1/((k:ℝ)+2-b)) := by
  intro t ht
  obtain ⟨hr, hu⟩ := h t ht
  refine ⟨Step.power_rigid T k t ht hr, ?_⟩
  obtain ⟨C, hC, bound⟩ := anchor_upper (T.power t) k b hb hb' hr hu
  refine ⟨C, hC, ?_⟩
  intro W _ G _ hfree
  exact bound G (fun hA => hfree (Step.anchored_occurs T k t hA))

end E571.Shape

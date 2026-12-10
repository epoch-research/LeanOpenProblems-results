import Submission.RollRate25
import Submission.RollQuant20

/-! # Realization of the unclipped rate on the chosen rolling clock -/
namespace Erdos66.Roll.Schedule20.Rates
open Filter Erdos66.ArchWeights
variable {M : Model}

/-- Frequencies sampled on actual epoch cells are eventually untruncated. -/
theorem rate_key_eq (H : Rates M) : ∀ᶠ t in atTop, ∀ a, M.N t ≤ a → a < M.N (t+1) →
    M.rate (M.key t a) = (M.den t:ℝ)*weight (a/M.U t * M.U t) := by
  apply M.eventually_rate_key_eq
  · filter_upwards [H.increment, H.width_inf.eventually_ge_atTop 1] with t hi hpos
    have hx : 0 < (width M t:ℝ) := Nat.cast_pos.mpr (by omega)
    have hθ : theta M t ≤ 1/2 := by
      unfold theta E66Aux20.Rolling.step
      rw [div_le_iff₀ (by positivity)]
      linarith [Real.log_le_sub_one_of_pos hx]
    have hs : 0 ≤ s M t := Real.log_nonneg (by exact_mod_cast M.U_pos t)
    exact hi.2.trans (mul_le_mul_of_nonneg_right (by linarith) hs)
  · filter_upwards [H.window] with t hw
    by_cases h : M.left t < t
    · have hc := (hw (M.left t) le_rfl h).2
      dsimp [width] at hc
      omega
    · omega

end Erdos66.Roll.Schedule20.Rates

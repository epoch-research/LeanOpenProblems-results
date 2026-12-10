import Submission.Round.SwitchExtract
import Submission.Round.RoundedSize
import Submission.Round.InvolutionMass

namespace Detour713

/-- Quantitative elementary-abelian order obstruction for a padded Latin board. -/
theorem SwitchTable.order_window {m : ℕ} (T : SwitchTable m) (hm : 0 < m)
    (he : (T.error : ℝ) + m*T.holes ≤ (1/200000000 : ℝ)*(m : ℝ)^3) :
    ∃ r : ℕ, 9*m ≤ 10*2^r ∧ 98*2^r ≤ 100*m := by
  obtain ⟨S,h⟩ := T.exists_isFamily_of_real_cost hm he
  obtain ⟨K,_,_,h₁,h₂,h₃⟩ := h.exists_roundedGroup hm
  obtain ⟨r,hr⟩ := card_power_two_of_three_quarters h₃
  rw [hr] at h₁ h₂
  exact ⟨r,h.large.trans (Nat.mul_le_mul_left _ h₁),h₂.trans (Nat.mul_le_mul_left _ h.cap)⟩

end Detour713

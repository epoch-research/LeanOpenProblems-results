import Submission.E773.GramFinite1
import Submission.E773.GramNumeric
import Submission.E773.GramParityInput
import Submission.E773.ThinMajor3

/-! # The unconditional matched Gram estimate -/

namespace E773.Matched
open E773.Gram

/-- Apply both inverse theorems at a common packet height and calibrate the
resulting finite Gram bound along the rich filter. -/
theorem gramPower : GramPower := by
  apply gramPower_of_finite (d := 1/30) (C := 20000000) (by norm_num) (by norm_num) 2 1 gramDegree
  intro Y D hY hD hpal hdeep B₁ B₂ _ _
  have h₁ : 1 ≤ D := by omega
  obtain ⟨hscale, hdY, hcard⟩ := gram_scale hD hdeep hpal
  have hcut : D^testDegree ≤ Y :=
    (pow_le_pow_right₀ h₁ (by decide : testDegree ≤ gramDegree)).trans hdeep
  unfold testDegree at hcut hscale
  exact gram_numeric hD (one_le_pow₀ h₁) hscale hdY hcard
    (fun b c h => thin_off_large_major (Y := Y) (D := D) (b := b) (c := c) hD hcut hpal h)
    (packet_parity_input hY hD (pow_le_pow_right₀ h₁ (by decide : 400 ≤ 2000000)))

end E773.Matched

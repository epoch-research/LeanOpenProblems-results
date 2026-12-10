import Submission.CertifiedRoot
import Submission.IntCert
import Submission.CoreTrig

/-! # An unconditional simultaneous root in the certified Cartesian box -/

namespace E97Core

theorem core_trig_bounds :
    |Real.cos angle - (C : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ) ∧
    |Real.sin angle - (S : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ) := by
  obtain ⟨hc, hs⟩ := TrigCert.cos_sin_bounds
  constructor
  · simpa only [angle, C, D, Int.cast_pow, Int.cast_ofNat] using hc.le
  · simpa only [angle, S, D, Int.cast_pow, Int.cast_ofNat] using hs.le

theorem core_root : ∃ z : Row → ℝ,
    (∀ i, |z i - x0 i| ≤ 1 / (R : ℝ)) ∧ ∀ e, barF z e = 0 :=
  exists_exact_bars bI bI_bound bjI_bound fI_bound centerI_bound
    core_trig_bounds.1 core_trig_bounds.2

end E97Core

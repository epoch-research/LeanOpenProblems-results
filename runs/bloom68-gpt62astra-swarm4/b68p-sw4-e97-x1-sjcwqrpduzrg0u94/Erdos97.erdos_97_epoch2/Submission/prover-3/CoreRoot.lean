import Submission.CoreCert
import Submission.CoreTrig
import Submission.CertifiedRoot

/-! # A simultaneous exact root of the 337 bar equations

The centre, box size and exact bar map are those of `CoreData`. Integer preconditioner
certificates and the trigonometric bounds discharge all hypotheses of `exists_exact_bars`.
-/

namespace E97Core

/-- The certified trigonometric estimates in the notation of the bar system. -/
theorem core_trig_bounds :
    |Real.cos angle - (C : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ) ∧
    |Real.sin angle - (S : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ) := by
  obtain ⟨hc, hs⟩ := TrigCert.cos_sin_bounds
  simpa only [angle, C, S, D, Int.cast_pow, Int.cast_ofNat] using And.intro hc.le hs.le

/-- A single configuration in the certified box satisfies every exact bar equation. -/
theorem core_root :
    ∃ x : Row → ℝ, (∀ i, |x i - x0 i| ≤ 1 / (R : ℝ)) ∧ (∀ e, barF x e = 0) :=
  exists_exact_bars bI bI_bound bjI_bound fI_bound centerI_bound
    core_trig_bounds.1 core_trig_bounds.2

end E97Core

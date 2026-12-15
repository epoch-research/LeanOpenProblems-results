import Submission.Ladder
import Submission.SmoothTones
import Submission.ShiftAverage

/-!
# Prime shifts of smooth numbers

The order of limits is important: the shift parameters are fixed before X
increases. Bounds on the smoothness cutoff and on the second test function
are uniform in that inner limit.
-/
noncomputable section
namespace ET
open Filter

theorem unmasked (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ v : ℝ in atTop, ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, (X:ℝ)^a ≤ y →
      ∀ g : ℕ → ℝ, OneBounded g →
      (∑ p ∈ shifts v, (1/(p:ℝ)) * |corr (p*X) (centered X y) g p|) ≤ ε * mass (shifts v) := by
  filter_upwards [shift_average (smooth_tones energy_criterion) a ε ha hε] with v hv
  filter_upwards [hv] with X hX
  exact fun y hy ↦ hX y hy (ST.centered_bounded X y)

end ET

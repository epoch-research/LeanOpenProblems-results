import FormalConjecturesUtil

/-! A general analytic reduction for counting functions of logarithmic exponent one. -/

open Nat Real Filter Set
open scoped Topology Asymptotics

namespace Erdos1057.Auxiliary

/-- For a nonnegative function bounded above by its argument, logarithmic
exponent one is equivalent to every fixed sublinear power lower bound. -/
theorem log_limit_iff_power_lower_bounds {f : ℝ → ℝ}
    (hnonneg : ∀ᶠ x in atTop, 0 ≤ f x)
    (hupper : ∀ᶠ x in atTop, f x ≤ x) :
    Tendsto (fun x ↦ Real.log (f x) / Real.log x) atTop (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, x ^ (1 - ε) ≤ f x := by
  constructor
  · intro h
    have hpos : ∀ᶠ x in atTop, 0 < f x := by
      filter_upwards [hnonneg, (tendsto_order.mp h).1 0 zero_lt_one,
        eventually_gt_atTop (1 : ℝ)] with x hfn hratio hx
      have hlog : 0 < Real.log (f x) :=
        (div_pos_iff_of_pos_right (Real.log_pos hx)).mp hratio
      exact lt_trans zero_lt_one ((Real.log_pos_iff hfn).mp hlog)
    intro ε hε
    filter_upwards [hpos, (tendsto_order.mp h).1 (1 - ε) (by linarith),
      eventually_gt_atTop (1 : ℝ)] with x hfx hratio hx
    apply (Real.rpow_le_iff_le_log (lt_trans zero_lt_one hx) hfx).mpr
    exact (le_div_iff₀ (Real.log_pos hx)).mp hratio.le
  · intro h
    have hpos : ∀ᶠ x in atTop, 0 < f x := by
      filter_upwards [h 1 zero_lt_one] with x hx
      have hx' : 1 ≤ f x := by simpa using hx
      exact zero_lt_one.trans_le hx'
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have he : 0 < (1 - a) / 2 := by linarith
      filter_upwards [h ((1 - a) / 2) he, hpos,
        eventually_gt_atTop (1 : ℝ)] with x hlow hfx hx
      have hl := (Real.rpow_le_iff_le_log (lt_trans zero_lt_one hx) hfx).mp hlow
      have hr := (le_div_iff₀ (Real.log_pos hx)).mpr hl
      exact lt_of_lt_of_le (by linarith : a < 1 - (1 - a) / 2) hr
    · intro a ha
      filter_upwards [hupper, hpos, eventually_gt_atTop (1 : ℝ)] with x hux hfx hx
      have hlog := Real.log_le_log hfx hux
      have hr : Real.log (f x) / Real.log x ≤ 1 := by
        apply (div_le_iff₀ (Real.log_pos hx)).mpr
        simpa using hlog
      exact hr.trans_lt ha


end Erdos1057.Auxiliary

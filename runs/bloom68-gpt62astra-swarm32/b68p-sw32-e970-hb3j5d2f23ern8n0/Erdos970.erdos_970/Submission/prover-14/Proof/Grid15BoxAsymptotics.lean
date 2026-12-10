import Mathlib

/-! # Uniform absorption of the dyad and divisor-tag logarithms

`B,C,R,ε` are fixed *before* the threshold. `M` can vary arbitrarily under
its stated upper bound, with no lower growth assumption. -/

namespace Grid15.Box
open Filter Real

/-- The factor `2` in front of `L^(2B)` is optional. Any fixed number of log
powers, including those from extra divisor tags, fits into an arbitrary exponent loss. -/
theorem eventually_polylog_le (R : ℕ) {B C ε : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, (M : ℝ) ≤ 2 * L^(2*B) →
      (C * (1 + Real.log M))^R ≤ L^ε := by
  let A := C * (1 + Real.log 2 + 2*B)
  have h := ((isLittleO_log_rpow_rpow_atTop (R : ℝ) hε).const_mul_left (A^R)).bound (c := 1) one_pos
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1, h]
    with L hL hlog hb M hM
  have h0 : 0 < L := zero_lt_one.trans_le hL
  have hm : Real.log M ≤ Real.log 2 + 2*B * Real.log L := by
    rcases Nat.eq_zero_or_pos M with rfl | hp
    · rw [Nat.cast_zero, Real.log_zero]; positivity
    · simpa only [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos h0 _).ne',
        Real.log_rpow h0] using Real.log_le_log (show (0 : ℝ) < M by exact_mod_cast hp) hM
  have hh : 1 + Real.log M ≤ (1 + Real.log 2 + 2*B) * Real.log L := by
    nlinarith only [hm, mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 + Real.log 2 by positivity)]
  calc
    _ ≤ (A * Real.log L)^R := pow_le_pow_left₀ (by positivity) (by
      dsimp [A]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh hC) _
    _ = A^R * (Real.log L)^R := mul_pow ..
    _ ≤ L^ε := (Real.le_norm_self _).trans (by
      simpa only [Real.rpow_natCast, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg h0.le ε)] using hb)

/-- A direct denominator-to-bias transfer. For instance `a=2` covers an input
gain at least `M/(2(1+log M))²`; `R` counts all box/tag logarithms. -/
theorem eventually_bias_of_gain (k a R : ℕ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, 0 < M → (M : ℝ) ≤ 2 * L^(2*B) → ∀ Q : ℝ,
      (M : ℝ) / (2 * (1 + Real.log M))^a ≤ Q →
      L^(-(k : ℝ)-ε) ≤ Q / ((M : ℝ) * L^k * (2 * (1 + Real.log M))^R) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_polylog_le (a+R) hB (C := 2) (by norm_num) hε]
    with L hL h M hp hM Q hQ
  let H := 2 * (1 + Real.log M)
  have hH : 0 < H := by dsimp [H]; positivity
  have hm : (0 : ℝ) < M := by exact_mod_cast hp
  calc
    _ = 1 / (L^k * L^ε) := by rw [show -(k : ℝ)-ε = -((k : ℝ)+ε) by ring, Real.rpow_neg hL.le,
                                      Real.rpow_add hL, Real.rpow_natCast, one_div]
    _ ≤ 1 / (L^k * H^(a+R)) := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (h M hM) (by positivity))
    _ = ((M : ℝ)/H^a) / (M * L^k * H^R) := by rw [pow_add]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hQ (by positivity)

end Grid15.Box

import FormalConjecturesUtil

/-!
# Growth from the cubic cardinal bound
-/

namespace Erdos126

open Filter

/-- A cubic bound on `n` in terms of `f n + 1` forces `f n / log n` to diverge to infinity. -/
theorem tendsto_div_log_of_card_le (f : ℕ → ℕ) (h : ∀ n, n ≤ 20 * (f n + 1) ^ 3) :
    Filter.Tendsto (fun n => f n / Real.log n) Filter.atTop Filter.atTop := by
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hsmall : Asymptotics.IsLittleO atTop
      (fun n : ℕ => Real.log n ^ (3 : ℕ)) (fun n => (n : ℝ)) := by
    simpa only [Real.rpow_ofNat, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (s := 1) 3 zero_lt_one).natCast_atTop
  refine tendsto_atTop.2 fun b => ?_
  -- The extra logarithm absorbs the `+ 1` in the cardinal bound.
  have hbound := (hsmall.const_mul_left (20 * (b + 1) ^ 3)).eventuallyLE
  filter_upwards [hlog, hbound] with n hlogn hn
  have hscale : 20 * ((b + 1) * Real.log n) ^ 3 ≤ (n : ℝ) := by
    rw [mul_pow, ← mul_assoc]
    exact (Real.le_norm_self _).trans (hn.trans_eq (Real.norm_natCast n))
  have hcard : (n : ℝ) ≤ 20 * ((f n : ℝ) + 1) ^ 3 := by exact_mod_cast h n
  have hlinear : (b + 1) * Real.log n ≤ (f n : ℝ) + 1 :=
    le_of_pow_le_pow_left₀ (by decide) (by positivity)
      (le_of_mul_le_mul_left (hscale.trans hcard) (by norm_num : (0 : ℝ) < 20))
  apply (le_div_iff₀ (zero_lt_one.trans_le hlogn)).2
  rw [add_mul, one_mul] at hlinear
  linarith only [hlinear, hlogn]

end Erdos126

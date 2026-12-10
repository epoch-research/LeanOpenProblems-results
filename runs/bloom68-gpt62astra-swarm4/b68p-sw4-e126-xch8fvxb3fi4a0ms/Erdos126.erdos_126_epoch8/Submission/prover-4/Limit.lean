import FormalConjecturesUtil

/-! # Passing from a polynomial cardinality bound to growth beyond logarithmic -/

namespace E126
open Filter Asymptotics

/-- A cubic lower growth bound suffices to dominate the logarithm by an unbounded factor. -/
theorem tendsto_of_cubic {f : ℕ → ℕ} (C : ℕ)
    (h : ∀ᶠ n in atTop, n ≤ C + C * f n ^ 3) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  let M := max (1 : ℝ) R
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ho : (fun n : ℕ => ((C : ℝ)*M^3)*(Real.log n)^3) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    simpa only [Function.comp_def, Real.rpow_ofNat, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) (s := (1 : ℝ)) zero_lt_one).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_left ((C : ℝ)*M^3)
  filter_upwards [h, ho.bound (show 0 < (1/2 : ℝ) by norm_num), eventually_ge_atTop (2*C+2)]
    with n hn hlog hlarge
  have hlarge' : 2*(C : ℝ)+2 ≤ n := by exact_mod_cast hlarge
  have hlogp : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith [show 0 ≤ (C : ℝ) by positivity])
  have hn' : (n : ℝ) ≤ (C : ℝ) + C * (f n : ℝ)^3 := by exact_mod_cast hn
  simp only [Real.norm_of_nonneg (show 0 ≤ ((C : ℝ)*M^3)*(Real.log n)^3 by positivity),
    Real.norm_natCast] at hlog
  rw [le_div_iff₀ hlogp]
  by_contra! hf
  have hf' : (f n : ℝ) ≤ M * Real.log n := hf.le.trans <| mul_le_mul_of_nonneg_right
    (le_max_right _ _) hlogp.le
  have hlo : (C : ℝ) * (f n : ℝ)^3 ≤ ((C : ℝ)*M^3)*(Real.log n)^3 := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hf' 3) (by positivity)
  linarith

end E126

import FormalConjecturesUtil

/-! Cubic lower bounds imply superlogarithmic growth. -/

namespace Erdos126Proof

open Filter

/-- An eventual cubic lower bound forces growth faster than the logarithm. -/
theorem cubic_growth_limit_eventually (f : ℕ → ℕ)
    (h : ∀ᶠ n in atTop, n ≤ 1 + 16 * (f n) ^ 3) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let K : ℝ := max b 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC : 0 < 32 * K ^ 3 := by positivity
  have hsmall :=
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).def (inv_pos.mpr hC)
  filter_upwards [hsmall, h, eventually_ge_atTop (2 : ℕ)] with n hs hn hn2
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hs' : Real.log (n : ℝ) ^ 3 ≤ (32 * K ^ 3)⁻¹ * (n : ℝ) := by
    simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (le_of_lt hlog) 3),
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using hs
  have hm := mul_le_mul_of_nonneg_left hs' (le_of_lt hC)
  have hCne : 32 * K ^ 3 ≠ 0 := ne_of_gt hC
  simp only [← mul_assoc, mul_inv_cancel₀ hCne, one_mul] at hm
  have hn' : (n : ℝ) ≤ 1 + 16 * (f n : ℝ) ^ 3 := by exact_mod_cast hn
  have hf : (n : ℝ) ≤ 32 * (f n : ℝ) ^ 3 := by nlinarith
  have hp : (K * Real.log (n : ℝ)) ^ 3 ≤ (f n : ℝ) ^ 3 := by
    rw [mul_pow]
    nlinarith [hm.trans hf]
  have hkf : K * Real.log (n : ℝ) ≤ (f n : ℝ) :=
    le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.cast_nonneg _) hp
  exact (le_max_left b 1).trans ((le_div_iff₀ hlog).2 hkf)

/-- A uniform cubic lower bound forces growth faster than the logarithm. -/
theorem cubic_growth_limit (f : ℕ → ℕ)
    (h : ∀ n, n ≤ 1 + 16 * (f n) ^ 3) :
    Filter.Tendsto (fun n => (f n : ℝ) / Real.log n)
      Filter.atTop Filter.atTop :=
  cubic_growth_limit_eventually f (Filter.Eventually.of_forall h)

end Erdos126Proof

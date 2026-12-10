import FormalConjecturesUtil

namespace Erdos126

open Filter

theorem polyLimit {C : ℕ} {f : ℕ → ℕ} (h : ∀ n, n ≤ C * (f n + 1)^3) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro b
  by_cases hb : 0 < b
  · have hpos : (0 : ℝ) < 16 * ((C : ℝ) + 1) * b ^ 3 := by positivity
    have hl := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (one_div_pos.mpr hpos)
    have hl' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hl
    filter_upwards [hl', eventually_ge_atTop (C + 2)] with n hn hnC
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hf : 1 ≤ f n := by
      have hn := h n
      by_contra! h'
      have : f n = 0 := by omega
      simp [this] at hn
      omega
    have hf' : (1 : ℝ) ≤ f n := by exact_mod_cast hf
    change ‖Real.log (n : ℝ) ^ 3‖ ≤ (1 / _) * ‖(n : ℝ)‖ at hn
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog.le 3), Real.norm_natCast,
      one_div, mul_comm, ← div_eq_mul_inv] at hn
    have hsmall := (le_div_iff₀ hpos).mp hn
    apply (le_div_iff₀ hlog).mpr
    by_contra! hbig
    have hpow : (((f n : ℝ) + 1) ^ 3) ≤ (2 * b * Real.log (n : ℝ)) ^ 3 := by
      gcongr
      linarith
    have hsur : (n : ℝ) ≤ ((C : ℝ) + 1) * ((f n : ℝ) + 1)^3 := by
      calc (n : ℝ) ≤ C * ((f n : ℝ) + 1)^3 := by exact_mod_cast h n
           _ ≤ _ := by gcongr; linarith
    have hlarge := hsur.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    nlinarith only [hsmall, hlarge, hn1]
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    exact (le_of_not_gt hb).trans (div_nonneg (Nat.cast_nonneg _) hlog.le)

end Erdos126

import FormalConjecturesUtil

/-! # A polynomial lower bound implies growth faster than the logarithm -/

open Filter

namespace Erdos126

theorem asymptotic_of_bound (f : ℕ → ℕ)
    (hf : ∀ n, n ≤ 1 + 100 * (f n+1)^4) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  refine tendsto_atTop.mpr fun R => ?_
  let K := |R| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let c := (200*K^4)⁻¹
  have hC : 0 < c := by dsimp [c]; positivity
  have hc' : (200*K^4) * c = 1 := by dsimp [c]; exact mul_inv_cancel₀ (by positivity)
  have hcNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n:=4)).comp_tendsto hcNat |>.bound hC
  have hlog := (Real.tendsto_log_atTop.comp hcNat).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 3, hsmall, hlog] with n hn hsm hlg
  change 1 ≤ Real.log n at hlg
  have hl : 0 < Real.log n := by linarith
  change ‖Real.log n ^ 4‖ ≤ c * ‖(n:ℝ)‖ at hsm
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hsm
  by_contra! h
  change (f n:ℝ) / Real.log n < R at h
  have hf' : (f n:ℝ) + 1 ≤ K * Real.log n := by
    dsimp [K]
    rw [add_mul, one_mul]
    linarith only [(div_lt_iff₀ hl).mp h, mul_le_mul_of_nonneg_right (le_abs_self R) hl.le, hlg]
  have hf'' := pow_le_pow_left₀ (by positivity : 0 ≤ (f n:ℝ) + 1) hf' 4
  rw [mul_pow] at hf''
  have he := (mul_le_mul_of_nonneg_left hsm (by positivity : 0 ≤ 200*K^4))
  rw [← mul_assoc, hc', one_mul] at he
  have hfN : (n:ℝ) ≤ 1 + 100 * ((f n:ℝ) + 1)^4 := by exact_mod_cast hf n
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [he, hf'', hfN, hn']

end Erdos126

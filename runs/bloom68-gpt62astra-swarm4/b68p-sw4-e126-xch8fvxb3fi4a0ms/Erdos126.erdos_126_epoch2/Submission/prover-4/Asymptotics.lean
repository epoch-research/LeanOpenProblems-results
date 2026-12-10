import FormalConjecturesUtil

/-! Passing from a polynomial cardinality bound to the desired limit. -/

open Filter
namespace Erdos126
lemma superlog_of_card_bound (f : ℕ → ℕ) (h : ∀ n, n ≤ 1024 * (f n + 2)^4) :
  Tendsto (fun n => f n / Real.log n) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  let T := max b 1 + 2
  have hT : 0 < T := by dsimp [T]; have := le_max_right b 1; linarith
  have hc : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (Real.tendsto_log_atTop.comp hc).eventually_ge_atTop 1
  have he := hc.eventually ((Real.isLittleO_pow_log_id_atTop (n := 4)).bound
    (show 0 < (2048*T^4)⁻¹ by positivity))
  filter_upwards [hl, he, eventually_ge_atTop 1] with n hlog heps hn
  change 1 ≤ Real.log n at hlog
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity),
    abs_of_nonneg (show 0 ≤ (Real.log n)^4 by positivity)] at heps
  apply (le_div_iff₀ (by linarith : 0 < Real.log n)).mpr
  by_contra! hlow
  have hub : (f n : ℝ) + 2 ≤ T * Real.log n := by
    have hb : b + 2 ≤ T := by dsimp [T]; gcongr; exact le_max_left ..
    nlinarith only [hlow, mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ Real.log n), hlog]
  have hhalf : (n : ℝ) ≤ n/2 := calc
    (n : ℝ) ≤ 1024 * ((f n:ℝ) + 2)^4 := by exact_mod_cast h n
    _ ≤ 1024 * (T * Real.log n)^4 := by gcongr
    _ = (1024*T^4) * (Real.log n)^4 := by ring
    _ ≤ (1024*T^4) * ((2048*T^4)⁻¹ * n) := by gcongr
    _ = n/2 := by field_simp; ring
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith
end Erdos126

import Mathlib

namespace Erdos126Aux

open Filter in
lemma tendsto_of_cubic {f : ℕ → ℕ} (h : ∀ n, n ≤ 3 + 16 * f n ^ 3) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hlog := ((Real.isLittleO_pow_log_id_atTop (n := 3)).const_mul_left
    (32 * b ^ 3)).eventuallyLE.natCast_atTop
  filter_upwards [hlog, (eventually_ge_atTop (6 : ℝ)).natCast_atTop] with n hsmall hn
  have h₁ : 32 * (b * Real.log n) ^ 3 ≤ n := by
    simpa only [mul_pow, mul_assoc, id_eq, Real.norm_natCast] using
      (Real.le_norm_self _).trans hsmall
  have h₂ : (n : ℝ) ≤ 3 + 16 * (f n : ℝ) ^ 3 := by exact_mod_cast h n
  have hpos : 0 < Real.log n := Real.log_pos (by linarith only [hn])
  apply (le_div_iff₀ hpos).2
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  -- Since n ≥ 6, the additive 3 in h₂ is at most n / 2.
  linarith only [h₁, h₂, hn]

end Erdos126Aux

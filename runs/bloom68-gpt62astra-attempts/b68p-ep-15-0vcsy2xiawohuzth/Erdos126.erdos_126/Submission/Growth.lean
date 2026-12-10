import FormalConjecturesUtil

/-! Growth relative to the logarithm from a cubic upper bound on `n`. -/

namespace Erdos126Aux

open Filter

/-- A cubic bound on `n` forces `f n` to grow faster than `log n`. -/
theorem limit_of_cubic_bound {f : ℕ → ℕ} (h : ∀ n, n ≤ 257 * (f n + 1)^3) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1 : ℝ) hlog)
  -- Eventually `(log n)^6 ≤ n / 257`, so taking cube roots bounds `(log n)^2`.
  have h6 := (Real.isLittleO_pow_log_id_atTop (n := 6)).natCast_atTop.bound
    (by norm_num : 0 < (257 : ℝ)⁻¹)
  filter_upwards [h6, hlog.eventually_ge_atTop 1] with n hn h1
  have hc : (n : ℝ) ≤ 257 * ((f n : ℝ) + 1)^3 := by exact_mod_cast h n
  have h2 : Real.log n ^ 2 ≤ (f n : ℝ) + 1 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    simp only [id_eq, Real.norm_natCast,
      Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) 6)] at hn
    linarith only [hn, hc]
  exact (le_div_iff₀ (zero_lt_one.trans_le h1)).2 (by linarith only [h2, h1])

end Erdos126Aux

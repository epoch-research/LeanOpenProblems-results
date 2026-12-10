import FormalConjecturesUtil

/-! Growth consequence of the cubic bound for restricted sums. -/

open Filter

namespace E126


theorem limit_of_cubic (f : ℕ → ℕ) (h : ∀ n, n ≤ 300 * (f n + 1) ^ 3) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  rw [tendsto_atTop]
  intro C
  let K : ℝ := max C 1
  have hCK : C ≤ K := le_max_left _ _
  have h1K : 1 ≤ K := le_max_right _ _
  let c : ℝ := 300 * (K + 1)^3
  have hc : 0 < c := by dsimp only [c]; positivity
  have hLog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => Real.log n ^ 3 / n) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hLog.eventually_ge_atTop 1, eventually_gt_atTop 0,
      hsmall.eventually (gt_mem_nhds (one_div_pos.mpr hc))] with n hl hn hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl' : 0 < Real.log n := by linarith
  have hs' : Real.log n ^ 3 / n < 1 / c := hs
  have hcn : c * Real.log n ^ 3 < (n : ℝ) := by
    rw [div_lt_div_iff₀ hn' hc] at hs'
    linarith
  refine hCK.trans ((le_div_iff₀ hl').mpr ?_)
  by_contra! hbad
  have hcub : (f n : ℝ) + 1 ≤ (K + 1) * Real.log n := by linarith
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (f n : ℝ) + 1) hcub 3
  have h' : (n : ℝ) ≤ 300 * ((f n : ℝ) + 1)^3 := by exact_mod_cast h n
  have h'' : (n : ℝ) ≤ c * (Real.log n)^3 := calc
    (n : ℝ) ≤ 300 * ((f n : ℝ) + 1)^3 := h'
    _ ≤ 300 * ((K + 1) * Real.log n)^3 := by linarith
    _ = c * (Real.log n)^3 := by dsimp [c]; ring
  exact hcn.not_ge h''

end E126

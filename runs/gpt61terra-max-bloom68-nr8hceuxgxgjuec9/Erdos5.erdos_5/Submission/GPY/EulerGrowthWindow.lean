import Submission.GPY.ScaledZetaUniform

/-!
# Logarithmic-window Euler products grow slower than the scale

The previously verified logarithmic-power magnitude bounds imply that each
normalized Euler product, divided by `L`, tends uniformly to zero over all
fixed-size tuples in windows `H ≤ A L`.  This is used to multiply the
`O(1/L)` zeta-pole error by a possibly growing singular-series factor.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.EulerGrowthWindow
open GPY.ScaleBounds GPY.LogWindowBounds GPY.UniformEulerProduct

/-- A logarithmic-power majorant for the tuple window is `o(L)`, uniformly
in all `H ≤ A L`. -/
theorem eventually_window_log_pow_div_small
    (A C : ℝ) (m : ℕ) (hA : 0 ≤ A) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ H : ℕ, (H : ℝ) ≤ A * L →
      C * logScale H ^ m / L ≤ ε := by
  let D : ℝ := 1 + Real.log (A + 4)
  let K : ℝ := C * D ^ m
  have hD : 0 ≤ D := by
    dsimp [D]
    linarith [Real.log_nonneg (show 1 ≤ A + 4 by linarith)]
  have hlim : Tendsto (fun L : ℝ => K * ((1 + Real.log L) ^ m / L)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_log_one_add_pow_div m).const_mul K
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually_lt_const hε] with L hL hsmall H hH
  have hF : 0 ≤ 1 + Real.log L := by linarith [Real.log_nonneg hL]
  have hscale := (log_window_le A L hA hL H hH).1
  have hp : logScale H ^ m ≤ (D * (1 + Real.log L)) ^ m :=
    pow_le_pow_left₀ (le_trans (by norm_num) (logScale_ge_one H)) (by simpa [D] using hscale) m
  have hmul := mul_le_mul_of_nonneg_left hp hC
  have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ L by linarith)
  have hbound : C * logScale H ^ m / L ≤ K * ((1 + Real.log L) ^ m / L) := by
    calc
      _ ≤ C * (D * (1 + Real.log L)) ^ m / L := hdiv
      _ = _ := by simp only [K, mul_pow]; ring
  exact hbound.trans hsmall.le

/-- The normalized mass Euler product is uniformly `o(L)` on logarithmic
windows, for all right-half-plane arguments. -/
theorem mass_product_div_scale_uniform (k : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H →
      ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re →
        ‖∏' p : ℕ, GPY.MassEulerAnalytic.factor S p (s, t)‖ / L ≤ ε := by
  obtain ⟨C, hC, m, hbound⟩ := mass_euler_product_uniform k
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_window_log_pow_div_small A C m hA hC.le ε hε] with L hL hsmall H S hH hk hsup s t hs ht
  have h := hbound H S hk hsup s t hs ht
  exact (div_le_div_of_nonneg_right h (by linarith)).trans (hsmall H hH)

/-- The analogous result for prime-conditioned products and every
inside/outside shift. -/
theorem prime_product_div_scale_uniform (k : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ) (h : ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H → h ≤ H →
      ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re →
        ‖∏' p : ℕ, GPY.PrimeEulerAnalytic.factor S h p (s, t)‖ / L ≤ ε := by
  obtain ⟨C, hC, m, hbound⟩ := prime_euler_product_uniform k
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_window_log_pow_div_small A C m hA hC.le ε hε] with L hL hsmall H S h hH hk hsup hh s t hs ht
  have hbound' := hbound H S h hk hsup hh s t hs ht
  exact (div_le_div_of_nonneg_right hbound' (by linarith)).trans (hsmall H hH)

#print axioms eventually_window_log_pow_div_small
#print axioms mass_product_div_scale_uniform
#print axioms prime_product_div_scale_uniform
end GPY.EulerGrowthWindow

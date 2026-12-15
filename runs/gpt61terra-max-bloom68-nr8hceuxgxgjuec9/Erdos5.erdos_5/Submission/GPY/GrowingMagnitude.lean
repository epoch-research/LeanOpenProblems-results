import Submission.GPY.GrowingRadius

/-!
# Logarithmic magnitude bounds for normalized Euler products

For logarithmic windows, the previously proved product bounds can be
expressed as a fixed power of `1 + log L`, uniformly for all arguments in
the right half-plane.  These bounds and the quantitative variation estimates
are ingredients in a growing-frequency-box limit.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 3000000
namespace GPY.GrowingMagnitude
open GPY.ScaleBounds GPY.LogWindowBounds GPY.UniformEulerProduct GPY.SingularConvergence

/-- Replace `logScale H` by a fixed multiple of `1 + log L` when the tuple
window has length at most `A L`. -/
theorem window_log_power_bound (A C L : ℝ) (m H : ℕ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hL : 1 ≤ L) (hH : (H : ℝ) ≤ A * L) :
    C * logScale H ^ m ≤
      (C * (1 + Real.log (A + 4)) ^ m) * (1 + Real.log L) ^ m := by
  have hscale := (log_window_le A L hA hL H hH).1
  have hscale0 : 0 ≤ logScale H := le_trans (by norm_num) (logScale_ge_one H)
  have hp := pow_le_pow_left₀ hscale0 hscale m
  have hh := mul_le_mul_of_nonneg_left hp hC
  calc
    _ ≤ C * ((1 + Real.log (A + 4)) * (1 + Real.log L)) ^ m := hh
    _ = _ := by rw [mul_pow]; ring

/-- Uniform mass-product magnitude in terms of the logarithmic scale. -/
theorem mass_product_norm_log (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 < D ∧ ∃ q : ℕ, ∀ L : ℝ, 1 ≤ L → ∀ (H : ℕ) (S : Finset ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H →
      ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re →
        ‖∏' p : ℕ, GPY.MassEulerAnalytic.factor S p (s, t)‖ ≤
          D * (1 + Real.log L) ^ q := by
  obtain ⟨C, hC, m, hbound⟩ := mass_euler_product_uniform k
  let D := C * (1 + Real.log (A + 4)) ^ m
  have hW : 1 ≤ 1 + Real.log (A + 4) := by
    linarith [Real.log_nonneg (show 1 ≤ A + 4 by linarith)]
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, m, ?_⟩
  intro L hL H S hH hk hs s t hs0 ht0
  exact (hbound H S hk hs s t hs0 ht0).trans (window_log_power_bound A C L m H hA hC.le hL hH)

/-- Uniform prime-conditioned product magnitude in terms of the
logarithmic scale. -/
theorem prime_product_norm_log (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 < D ∧ ∃ q : ℕ, ∀ L : ℝ, 1 ≤ L → ∀ (H : ℕ) (S : Finset ℕ) (h : ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H → h ≤ H →
      ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re →
        ‖∏' p : ℕ, GPY.PrimeEulerAnalytic.factor S h p (s, t)‖ ≤
          D * (1 + Real.log L) ^ q := by
  obtain ⟨C, hC, m, hbound⟩ := prime_euler_product_uniform k
  let D := C * (1 + Real.log (A + 4)) ^ m
  have hW : 1 ≤ 1 + Real.log (A + 4) := by
    linarith [Real.log_nonneg (show 1 ≤ A + 4 by linarith)]
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, m, ?_⟩
  intro L hL H S h hH hk hs hh s t hs0 ht0
  exact (hbound H S h hk hs hh s t hs0 ht0).trans (window_log_power_bound A C L m H hA hC.le hL hH)

#print axioms window_log_power_bound
#print axioms mass_product_norm_log
#print axioms prime_product_norm_log
end GPY.GrowingMagnitude

import Submission.Maynard.GrowingWheel
import Submission.GPY.PrimeReciprocalProduct
import Submission.GPY.TotientHarmonic

/-!
# Relative size of the growing-wheel collision errors

The inverse wheel density `W/φ(W)` for `W=primorial D` is bounded by a
fixed power of `1+log D`.  Thus any fixed power of `W/φ(W)` times `D⁻¹/²`
tends to zero.  In particular the power-saving collision and off-slice
bounds remain negligible after normalization by the appropriate growing
wheel density.  No diagonal asymptotic is assumed here.
-/

open Filter Finset Real
open scoped BigOperators Topology

namespace Maynard.WheelRatio

open GPY.ScaleBounds GPY.TotientHarmonic GPY.PrimeReciprocalProduct
open Maynard.GrowingWheel

/-- A local totient-ratio factor is at most `1+2/p`. -/
theorem totient_factor_le_one_add_two_div {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp0
  have hfac : 0 < 1 - (p : ℝ)⁻¹ := by
    have hi : (p : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
      simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) hp2
    linarith
  rw [← one_div]
  apply (div_le_iff₀ hfac).2
  field_simp
  nlinarith

/-- The inverse density of primorial wheels is bounded by a fixed power of
`1+log D`, uniformly for all `D`. -/
theorem primorial_totient_ratio_le_logScale_pow :
    ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, ∀ D : ℕ,
      (primorial D : ℝ) / ((primorial D).totient : ℝ) ≤ C * logScale D ^ q := by
  obtain ⟨C, hC, q, hprod⟩ := prime_product_le_logScale_pow 2 (by norm_num)
  refine ⟨C, hC, q, ?_⟩
  intro D
  have hpbound (p : ℕ) (hp : p ∈ (primorial D).primeFactors) : p.Prime ∧ p ≤ D := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact ⟨hprime, hprime.dvd_primorial_iff.mp (Nat.dvd_of_mem_primeFactors hp)⟩
  rw [totient_ratio_eq_product _ (primorial_pos D)]
  calc
    _ ≤ ∏ p ∈ (primorial D).primeFactors, (1 + 2 / (p : ℝ)) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hpbound p hp).1.two_le
        have hi : (p : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
          simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) hp2
        exact inv_nonneg.mpr (by linarith)
      · intro p hp
        exact totient_factor_le_one_add_two_div (hpbound p hp).1
    _ ≤ _ := hprod D (primorial D).primeFactors hpbound

/-- Any fixed power of the inverse wheel density times `D⁻¹/²` vanishes. -/
theorem tendsto_primorial_ratio_pow_mul_sqrt_inv (m : ℕ) :
    Tendsto (fun D : ℕ =>
      ((primorial D : ℝ) / ((primorial D).totient : ℝ)) ^ m *
        Real.sqrt (1 / (D : ℝ))) atTop (𝓝 0) := by
  obtain ⟨C, hC, q, hratio⟩ := primorial_totient_ratio_le_logScale_pow
  have hlim : Tendsto (fun D : ℕ => C ^ m *
      (logScale D ^ (q * m) / Real.sqrt (D : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_logScale_pow_div_sqrt (q * m)).const_mul (C ^ m)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [] with D
    exact mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
      (Real.sqrt_nonneg _)
  · filter_upwards [] with D
    have hratio0 : 0 ≤ (primorial D : ℝ) / ((primorial D).totient : ℝ) := by positivity
    have hp := pow_le_pow_left₀ hratio0 (hratio D) m
    have hmul := mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (1 / (D : ℝ)))
    calc
      _ ≤ (C * logScale D ^ q) ^ m * Real.sqrt (1 / (D : ℝ)) := hmul
      _ = C ^ m * (logScale D ^ (q * m) / Real.sqrt (D : ℝ)) := by
        rw [mul_pow, ← pow_mul, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1)]
        simp only [Real.sqrt_one, div_eq_mul_inv]
        ring

/-- The same result along the explicit slowly growing wheel. -/
theorem tendsto_wheel_ratio_pow_mul_sqrt_inv (m : ℕ) :
    Tendsto (fun X : ℕ =>
      ((wheel X : ℝ) / ((wheel X).totient : ℝ)) ^ m *
        Real.sqrt (1 / (wheelDepth X : ℝ))) atTop (𝓝 0) := by
  simpa only [wheel, Function.comp_def] using
    (tendsto_primorial_ratio_pow_mul_sqrt_inv m).comp tendsto_wheelDepth

#print axioms totient_factor_le_one_add_two_div
#print axioms primorial_totient_ratio_le_logScale_pow
#print axioms tendsto_primorial_ratio_pow_mul_sqrt_inv
#print axioms tendsto_wheel_ratio_pow_mul_sqrt_inv

end Maynard.WheelRatio

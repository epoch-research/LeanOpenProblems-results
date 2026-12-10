import Submission.Framework
import Submission.Extremal

/-!
# A polynomial cardinality bound implies the Erdős 126 limit

This module is conditional on a uniform bound
`A.card ≤ C * (value A + 1) ^ d`. It does not assert that bound.
The exact attained minimum from `Submission.Extremal` satisfies the same
inequality. Taking logarithms, using `log x / x → 0`, and taking reciprocals
then gives divergence of the minimum divided by `log n`.
-/

open Filter
open scoped Topology

namespace Erdos126Support

/-- A polynomial cardinality bound applied to an attained minimizer. -/
lemma le_polynomial_minimum (C d : ℕ)
    (hbound : ∀ A : Finset ℕ, A.card ≤ C * (value A + 1) ^ d) (n : ℕ) :
    n ≤ C * (minimum n + 1) ^ d := by
  obtain ⟨A, hA, hv⟩ := exists_minimizer n
  simpa only [hA, hv] using hbound A

/-- Under the polynomial bound, `log n` is negligible compared with the exact
minimum. All statements here retain the bound as an explicit hypothesis. -/
theorem log_div_minimum_tendsto_zero_of_polynomial_bound (C d : ℕ) (hC : 0 < C)
    (hbound : ∀ A : Finset ℕ, A.card ≤ C * (value A + 1) ^ d) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (minimum n : ℝ)) atTop (𝓝 0) := by
  have hm : Tendsto (fun n : ℕ => (minimum n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_minimum
  have hm1 : Tendsto (fun n : ℕ => (minimum n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hm
  have hlog : Tendsto
      (fun n : ℕ => Real.log ((minimum n : ℝ) + 1) / (minimum n : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_neg_cancel_right] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hm1
  have hupper : Tendsto
      (fun n : ℕ =>
        (Real.log (C : ℝ) + (d : ℝ) * Real.log ((minimum n : ℝ) + 1)) /
          (minimum n : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
      (hm.const_div_atTop (Real.log (C : ℝ))).add (hlog.const_mul (d : ℝ))
  have hlog_le (n : ℕ) (hn : 0 < n) :
      Real.log (n : ℝ) ≤
        Real.log (C : ℝ) + (d : ℝ) * Real.log ((minimum n : ℝ) + 1) := by
    have hreal : (n : ℝ) ≤ (C : ℝ) * ((minimum n : ℝ) + 1) ^ d := by
      exact_mod_cast le_polynomial_minimum C d hbound n
    have h := Real.log_le_log (by exact_mod_cast hn) hreal
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_le_div_of_nonneg_right (hlog_le n hn) (Nat.cast_nonneg _)

/-- The exact minimum grows faster than `log n` if the uniform polynomial bound
holds with positive constants and degree. -/
theorem minimum_div_log_tendsto_of_polynomial_bound (C d : ℕ) (hC : 0 < C) (hd : 0 < d)
    (hbound : ∀ A : Finset ℕ, A.card ≤ C * (value A + 1) ^ d) :
    Tendsto (fun n : ℕ => (minimum n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  have hm : Tendsto (fun n : ℕ => (minimum n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_minimum
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) / (minimum n : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℕ), hm.eventually_ge_atTop (d : ℝ)] with n hn hmn
    exact div_pos (Real.log_pos (by exact_mod_cast hn)) ((Nat.cast_pos.mpr hd).trans_le hmn)
  have hz : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (minimum n : ℝ))
      atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨log_div_minimum_tendsto_zero_of_polynomial_bound C d hC hbound, hpos⟩
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hz

/-- The requested generic conversion for positive polynomial constants and
any function satisfying the original greatest-universal-lower-bound property.
The polynomial bound is an assumption, not a conclusion of this module. -/
theorem target_of_polynomial_bound (C d : ℕ) (hC : 0 < C) (hd : 0 < d)
    (hbound : ∀ A : Finset ℕ, A.card ≤ C * (value A + 1) ^ d)
    (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest {m | ∀ A : Finset ℕ, A.card = n → m ≤ value A} (f n)) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  rw [eq_minimum hf]
  exact minimum_div_log_tendsto_of_polynomial_bound C d hC hd hbound

end Erdos126Support
